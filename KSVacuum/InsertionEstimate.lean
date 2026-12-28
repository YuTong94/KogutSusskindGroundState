import KSVacuum.GaussianPairing

/-!
# Bounded multiplier estimates and dimension-independent Gaussian scaling
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {J : Type} {r : Finset J} {f : J → I} {v : ℝ}

def coefficient (L : ℝ) (n : ℕ) :=
  1 + n * (2*n.factorial*exp (1/2+L))

namespace Potential
variable (h : Potential L V) (b : v ∈ Set.Icc (0:ℝ) 1) (hz : 0 < z) (hu : z ≤ 1)
include h b hz hu


theorem absolute (r : Finset J) (f : J → I) :
    expectation z v V (fun x => |mono r f x|) ≤ coefficient L r.card * (√z)^r.card := by
  rcases r.eq_empty_or_nonempty with e|p
  · subst r
    have l := h.normalization b hz
    simp [coefficient,expectation,mono,show moment z V (fun _ => 1) v = mass z V v from rfl,
      div_self l.ne']
  apply (h.mixed_bound b hz hu p f).trans
  unfold coefficient
  rw [add_mul,one_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  exact le_of_eq (by ring)

theorem insertion (r : Finset J) (f : J → I) {D : (I → ℝ) → ℝ}
    (d : Continuous D) {B : ℝ} (q : ∀ x, |D x| ≤ B) :
    |expectation z v V (fun x => mono r f x * D x)| ≤
      B * (coefficient L r.card * (√z)^r.card) := by
  have hb := (abs_nonneg _).trans (q 0)
  have m := h.mono_abs b hz hu r f
  have n := h.mono_insert b hz hu r f d q
  have e := h.normalization b hz
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.absolute b hz hu r f) hb)
  rw [expectation,expectation,abs_div,abs_of_pos e,moment,moment,← mul_div_assoc,
    div_le_div_iff_of_pos_right e,← integral_const_mul,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono n.norm (m.const_mul B)
  intro x
  dsimp only
  rw [Real.norm_eq_abs,evaluated,abs_mul,abs_of_pos (weight_pos ..),abs_mul,evaluated,
    ← mul_assoc,mul_comm B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q x) (abs_nonneg _))
    (weight_pos ..).le

end Potential

end KSVacuum.Perturbed
