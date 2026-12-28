import KSVacuum.SlabUniformNorm

/-!
# Comparison to the zero-frequency graph norm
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

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

def compareCost (B : ℝ) := 7 + √(36*B)

theorem compare_ge (B : ℝ) : 1 ≤ compareCost B := by
  unfold compareCost; linarith [sqrt_nonneg (36*B)]

def size (k : ℕ) (D : ℂ) (c t : ℝ) (v : System N m) :=
  W k D c t v.1 + ‖v.2.1‖ + ‖v.2.2‖

theorem size_nonneg (v : System N m) : 0 ≤ size k D c t v := by
  unfold size W; positivity

include a a'

theorem divergence_shift (Y : Fields N) :
    ‖adjoint (G k D N) Y‖ ≤ ‖adjoint (G k D' N) Y‖ + 4*‖Y‖ := by
  let v := adjoint (G k D N) Y - adjoint (G k D' N) Y
  have z : ⟪v,v⟫_ℂ = ⟪G k D N v - G k D' N v,Y⟫_ℂ := by
    conv_lhs => rhs; unfold v
    conv_rhs => rw [inner_sub_left]
    rw [inner_sub_right,adjoint_inner_right,adjoint_inner_right]
  have l : ‖v‖ ≤ 4*‖Y‖ := by
    apply cancel_square (by positivity)
    rw [← norm_self,z]
    exact (norm_inner_le_norm _ _).trans
      (by linarith only [mul_le_mul_of_nonneg_right (grad_shift (k := k) a a' v) (norm_nonneg Y)])
  have b := norm_add_le v (adjoint (G k D' N) Y)
  rw [show v + adjoint (G k D' N) Y = adjoint (G k D N) Y from sub_add_cancel _ _] at b
  linarith only [l,b]

theorem A_compare (Y : Fields N) :
    ‖A k D c t N Y‖ ≤ 2*‖A k D' c t' N Y‖ + √(36*B)*‖Y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have w : 0 ≤ 36*B := by have := a.positive; positivity
  rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt w]
  linarith only [A_shift (k := k) a a' Y,sq_nonneg ‖A k D' c t' N Y‖,
    show 0 ≤ 2 * (2 * ‖A k D' c t' N Y‖) * (√(36*B)*‖Y‖) by positivity]

theorem size_compare (v : System N m) :
    size k D c t v ≤ compareCost B * size k D' c t' v := by
  have h : 7 ≤ compareCost B := le_add_of_nonneg_right (sqrt_nonneg _)
  have q := A_compare (k := k) a a' v.1
  rw [show √(36*B) = compareCost B - 7 by unfold compareCost; ring] at q
  unfold size W
  linarith only [q,divergence_shift (k := k) a a' v.1,norm_nonneg v.1,
    mul_le_mul_of_nonneg_right (show 2 ≤ compareCost B by linarith) (norm_nonneg (A k D' c t' N v.1)),
    mul_le_mul_of_nonneg_right (compare_ge B) (norm_nonneg (adjoint (G k D' N) v.1)),
    mul_le_mul_of_nonneg_right (compare_ge B) (norm_nonneg v.2.1),
    mul_le_mul_of_nonneg_right (compare_ge B) (norm_nonneg v.2.2)]

end KSVacuum.Uneven.Slab
