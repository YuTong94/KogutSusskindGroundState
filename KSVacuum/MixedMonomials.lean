import KSVacuum.ScaledPotential

/-!
# Mixed scalar moments at fixed locations with arbitrary repetitions
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {J : Type} {r : Finset J} {f : J → I} {v : ℝ}

def mono (r : Finset J) (f : J → I) (x : I → ℝ) := ∏ j ∈ r, x (f j)

omit [Fintype I] [DecidableEq I] in
theorem mono_cont (r : Finset J) (f : J → I) : Continuous (mono r f) := by
  unfold mono
  fun_prop

omit [Fintype I] [DecidableEq I] in
theorem mixed (p : r.Nonempty) (f : J → I) (x : I → ℝ) :
    |mono r f x| ≤ ∑ j ∈ r, |x (f j)|^r.card := by
  obtain ⟨j,h,e⟩ := r.exists_max_image (fun j => |x (f j)|) p
  rw [mono,abs_prod]
  apply (Finset.prod_le_prod₀ (g:=fun _ => |x (f j)|) (fun _ _ => abs_nonneg _) e).trans
  rw [prod_const]
  exact single_le_sum (f:=fun k => |x (f k)|^r.card)
    (fun _ _ => pow_nonneg (abs_nonneg _) _) h

namespace Potential
variable (h : Potential L V) (b : v ∈ Set.Icc (0:ℝ) 1) (hz : 0 < z) (hu : z ≤ 1)
include h b hz hu

theorem mono_moment (p : r.Nonempty) (f : J → I) :
    Integrable (evaluated z V (fun x => |mono r f x|) v) ∧
    moment z V (fun x => |mono r f x|) v ≤
      r.card * (2*r.card.factorial*exp (1/2+L)*(√z)^r.card * mass z V v) := by
  let F (j : J) := evaluated z V (fun x => |x (f j)|^r.card) v
  have k (j : J) (_ : j ∈ r) : Integrable (F j) :=
    (h.powers b hz hu _ _).1
  have m := integrable_finsetSum r k
  have q (x : I → ℝ) :
      evaluated z V (fun y => |mono r f y|) v x ≤ ∑ j ∈ r, F j x := by
    simp only [F,evaluated,← sum_mul]
    exact mul_le_mul_of_nonneg_right (mixed p f x) (weight_pos ..).le
  have l : Integrable (evaluated z V (fun x => |mono r f x|) v) := by
    apply m.mono' (evaluated_continuous h.cont (mono_cont r f).abs z v).aestronglyMeasurable
    filter_upwards with x
    have n : 0 ≤ evaluated z V (fun y => |mono r f y|) v x :=
      mul_nonneg (abs_nonneg _) (weight_pos ..).le
    rw [Real.norm_eq_abs,abs_of_nonneg n]
    exact q x
  refine ⟨l,(integral_mono l m q).trans ?_⟩
  rw [integral_finsetSum r k,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun j _ => (h.powers b hz hu (f j) _).2)

end Potential

end KSVacuum.Perturbed
