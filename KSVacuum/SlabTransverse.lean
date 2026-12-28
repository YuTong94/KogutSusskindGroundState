import KSVacuum.SlabTriple

/-!
# The exact gradient splitting and transverse estimate at each frequency
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

def potential (q z : Triple) := dot q z / (square q : ℂ)
def transverse (q z : Triple) := z - potential q z • q

theorem square_zero (q : Triple) (a : square q = 0) : q = 0 := by
  have p (i : Fin 3) : ‖q i‖^2 ≤ square q := by
    fin_cases i <;> simp only [Fin.reduceFinMk,square] <;>
      linarith [sq_nonneg ‖q 0‖,sq_nonneg ‖q 1‖,sq_nonneg ‖q 2‖]
  funext i
  have e : ‖q i‖ = 0 := by nlinarith [p i]
  exact norm_eq_zero.mp e

theorem transverse_dot (q z : Triple) : dot q (transverse q z) = 0 := by
  by_cases h : square q = 0
  · simp [square_zero q h,dot]
  have v : (square q : ℂ) ≠ 0 := by exact_mod_cast h
  have a : dot q (transverse q z) = dot q z - potential q z * dot q q := by
    simp only [transverse,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [a,dot_self,potential,div_mul_cancel₀ _ v,sub_self]

theorem form_transverse (q z : Triple) : form c t q (transverse q z) = form c t q z := by
  rw [transverse,sub_eq_add_neg,← neg_smul,form_invariant]

theorem transverse_orth (q z : Triple) (b : ℂ) :
    square (transverse q z) ≤ square (transverse q z + b • q) := by
  rw [orthogonal _ _ (transverse_dot _ _)]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (square_pos q))

theorem time_floor (hc : 0 < c) (p : ℝ) :
    1 ≤ scale c * (1+p^2) * c⁻¹ := by
  rw [← div_eq_mul_inv,one_le_div hc]
  exact (scale_c hc).trans (le_mul_of_one_le_right (scale_pos hc).le (by nlinarith))

theorem form_pos (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (q z : Triple) :
    0 ≤ form c t q z := by
  have hp := stiffness_pos hc (show 0 ≤ momentum q by unfold momentum; positivity) ht
  unfold form electric magnetic
  positivity

theorem lower (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (q z : Triple) (a : dot q z = 0) :
    momentum q ^ 2 * square z ≤ scale c * (1+momentum q ^ 2) * form c t q z := by
  have v := lagrange q z
  rw [a,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at v
  apply le_trans (b := square q * square z)
  · apply mul_le_mul_of_nonneg_right _ (square_pos z)
    rw [momentum_sq,square]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [v,form,mul_add,← mul_assoc,← mul_assoc]
  exact add_le_add
    (le_mul_of_one_le_left (by unfold electric; positivity) (time_floor hc _))
    (le_mul_of_one_le_left (sq_nonneg _)
      (stiffness_floor hc (by unfold momentum; positivity) ht))

end KSVacuum.Uneven.Slab
