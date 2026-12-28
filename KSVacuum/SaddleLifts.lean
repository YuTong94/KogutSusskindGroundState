import KSVacuum.SlabParameters

/-!
# Bounds for the right inverses in the saddle norms
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

theorem three_terms (r s t : ℝ) :
    (r+s+t)^2 ≤ 3*(r^2+s^2+t^2) := by
  linarith only [sq_nonneg (r-s),sq_nonneg (s-t),sq_nonneg (t-r)]

include h p' a

theorem lift_field (v : Fields m) : W k D c t (R g f m N v) ≤ H B * ‖v‖ := by
  let u := R g f m N v
  have t₀ := R_bound h p' v
  have z := variation_nonneg (k := k) (field N u)
  have e : variation k (field N u) + ‖D‖^2 * ‖u‖^2 ≤ 4 * (liftCost * ‖v‖^2) := by
    change ‖u‖^2 + _ ≤ _ at t₀
    have r : ‖D‖^2 ≤ 4 := by nlinarith only [pow_le_pow_left₀ (norm_nonneg D) a.phase 2]
    linarith only [t₀,z,mul_le_mul_of_nonneg_right r (sq_nonneg ‖u‖)]
  have r := (adjoint_norm k D u).trans e
  have s := (A_norm a.length a.cosine k D u).trans
    (mul_le_mul a.aspect e (by have := z; positivity) a.positive.le)
  apply le_of_sq_le_sq _ (mul_nonneg (H_nonneg _) (norm_nonneg _))
  rw [mul_pow,a.H_sq]
  refine le_trans (three_terms ‖u‖ ‖A k D c t N u‖ ‖adjoint (G k D N) u‖) ?_
  change ‖u‖^2 + variation k (field N u) ≤ _ at t₀
  linarith only [t₀,z,r,s]

theorem lift_node (v : Nodes m) :
    ‖R₀ g f m N v‖ + ‖G k D N (R₀ g f m N v)‖ ≤ H B * ‖v‖ := by
  let u := R₀ g f m N v
  have r : ‖D‖^2 ≤ 4 := by nlinarith only [pow_le_pow_left₀ (norm_nonneg D) a.phase 2]
  have a₁ := R₀_bound h p' v
  have a₂ : ‖G k D N u‖^2 ≤ 4 * (liftCost * ‖v‖^2) := by
    rw [field_norm,G_apply,gradient_size,weight_smul,← node_norm]
    change ‖u‖^2 + weight (cdx k (node N u)) + weight (cdy k (node N u)) ≤ _ at a₁
    linarith only [a₁,weight_nonneg (cdx k (node N u)),weight_nonneg (cdy k (node N u)),
      mul_le_mul_of_nonneg_right r (sq_nonneg ‖u‖)]
  apply le_of_sq_le_sq _ (mul_nonneg (H_nonneg _) (norm_nonneg _))
  rw [mul_pow,a.H_sq]
  refine le_trans (AxisMap.twice_sum ‖u‖ ‖G k D N u‖) ?_
  change ‖u‖^2 + weight (cdx k (node N u)) + weight (cdy k (node N u)) ≤ _ at a₁
  linarith only [a₁,a₂,weight_nonneg (cdx k (node N u)),weight_nonneg (cdy k (node N u)),
    mul_nonneg (mul_nonneg a.positive.le liftCost_pos.le) (sq_nonneg ‖v‖),
    mul_nonneg liftCost_pos.le (sq_nonneg ‖v‖)]

end KSVacuum.Uneven.Slab
