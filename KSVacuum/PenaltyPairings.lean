import KSVacuum.SaddleNull

/-!
# Controlling the last saddle variable and the divergence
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

theorem norm_self {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    ‖⟪x,x⟫_ℂ‖ = ‖x‖^2 := by
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_coe_norm]

theorem cancel_square (a : 0 ≤ y) (b : x^2 ≤ x*y) : x ≤ y := by
  by_contra! e
  exact (not_lt_of_ge b) (by nlinarith only [mul_pos (a.trans_lt e) (sub_pos.mpr e)])

def residual (g f : AxisMap k) (D : ℂ) (Y : Fields N) (u : Nodes m) :=
  adjoint (G k D N) Y - adjoint (M g f N m) u

theorem pairing (Y : Fields N) (u : Nodes m) (v : Nodes N) :
    ⟪v,residual g f D Y u⟫_ℂ = ⟪G k D N v,Y⟫_ℂ - ⟪M g f N m v,u⟫_ℂ := by
  rw [residual,inner_sub_right,adjoint_inner_right,adjoint_inner_right]

include h p'

theorem M_adjoint (u : Nodes m) : ‖adjoint (M g f N m) u‖ ≤ 3 * ‖u‖ := by
  let v := adjoint (M g f N m) u
  apply cancel_square (by positivity)
  change ‖v‖^2 ≤ ‖v‖*_
  rw [← norm_self]
  conv_lhs => rhs; rhs; unfold v
  rw [adjoint_inner_right]
  exact (norm_inner_le_norm _ _).trans
    (by linarith only [mul_le_mul_of_nonneg_right (M_norm h p' v) (norm_nonneg u)])

theorem residual_bound (D : ℂ) (Y : Fields N) (u : Nodes m) :
    ‖adjoint (G k D N) Y‖ ≤ ‖residual g f D Y u‖ + 3 * ‖u‖ := by
  have z := norm_add_le (residual g f D Y u) (adjoint (M g f N m) u)
  rw [show residual g f D Y u + adjoint (M g f N m) u = adjoint (G k D N) Y
    from sub_add_cancel _ _] at z
  exact z.trans (by gcongr; exact M_adjoint h p' _)

include a in
theorem multiplier_control (Y : Fields N) (u : Nodes m) :
    ‖u‖ ≤ H B * (‖Y‖ + ‖residual g f D Y u‖) := by
  let v := R₀ g f m N u
  let d := residual g f D Y u
  have z := pairing (g := g) (f := f) (D := D) Y u v
  rw [show M g f N m v = u from MR h p' u] at z
  have b : ⟪u,u⟫_ℂ = ⟪G k D N v,Y⟫_ℂ - ⟪v,d⟫_ℂ := by
    unfold d; rw [z]; abel
  apply cancel_square (mul_nonneg (H_nonneg _) (by positivity))
  rw [← norm_self,b]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans ?_)
  have e : ‖v‖ + ‖G k D N v‖ ≤ H B * ‖u‖ := lift_node h p' a u
  change _ ≤ ‖u‖ * (H B * (‖Y‖ + ‖d‖))
  linarith only [mul_le_mul_of_nonneg_right e (add_nonneg (norm_nonneg Y) (norm_nonneg d)),
    mul_nonneg (norm_nonneg v) (norm_nonneg Y),
    mul_nonneg (norm_nonneg (G k D N v)) (norm_nonneg d)]

end KSVacuum.Uneven.Slab
