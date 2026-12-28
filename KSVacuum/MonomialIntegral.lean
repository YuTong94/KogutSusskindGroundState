import KSVacuum.MixedMonomials

/-!
# Integrability of monomials and bounded insertions
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {J : Type} {r : Finset J} {f : J → I} {v : ℝ}

namespace Potential
variable (h : Potential L V) (b : v ∈ Set.Icc (0:ℝ) 1) (hz : 0 < z) (hu : z ≤ 1)
include h b hz hu


theorem mono_abs (r : Finset J) (f : J → I) :
    Integrable (evaluated z V (fun x => |mono r f x|) v) := by
  rcases r.eq_empty_or_nonempty with e|e
  · subst r
    unfold evaluated
    simpa [mono] using (h.scale b).integrable hz
  exact (h.mono_moment b hz hu e f).1

theorem mono_insert (r : Finset J) (f : J → I) {D : (I → ℝ) → ℝ}
    (d : Continuous D) {B : ℝ} (q : ∀ x, |D x| ≤ B) :
    Integrable (evaluated z V (fun x => mono r f x * D x) v) := by
  apply ((h.mono_abs b hz hu r f).const_mul B).mono'
    (evaluated_continuous h.cont ((mono_cont r f).mul d) z v).aestronglyMeasurable
  filter_upwards with x
  rw [evaluated,Real.norm_eq_abs,abs_mul,Pi.mul_apply,abs_mul,abs_of_pos (weight_pos ..),evaluated,
    ← mul_assoc,mul_comm B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q x)
    (abs_nonneg _)) (weight_pos ..).le

theorem mono_integrable (r : Finset J) (f : J → I) :
    Integrable (evaluated z V (mono r f) v) := by
  simpa using h.mono_insert b hz hu r f (D:=fun _ => 1) continuous_const (B:=1) (by simp)

theorem leading (r : Finset J) (f : J → I) (i : I) :
    Integrable (evaluated z V (fun x => x i * mono r f x) v) := by
  classical
  let t := insert none (r.image some)
  let g : Option J → I := fun o => o.elim i f
  have e : mono t g = fun x => x i * mono r f x := by
    funext x
    rw [mono,show t = insert none (r.image some) from rfl,prod_insert (by simp),prod_image (Option.some_injective _).injOn]
    rfl
  rw [← e]
  exact h.mono_integrable b hz hu t g

end Potential

end KSVacuum.Perturbed
