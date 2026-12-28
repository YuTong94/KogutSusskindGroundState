import KSVacuum.SaddleOperator

/-!
# Testing the saddle equations against the lift and the solution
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

variable {Y : Fields N} {l : Fields m} {u : Nodes m} {X : ℝ}

theorem dual_multiplier (h : g.Regular m N) (p' : f.Regular m N) (a : Parameters D c t B)
    (hx : 0 ≤ X) (r : dual k D c t X (row g f D c t Y l u)) :
    ‖l‖ ≤ H B * (X + ‖A k D c t N Y‖ + ‖residual g f D Y u‖) := by
  let V := R g f m N l
  let d := residual g f D Y u
  let T := A k D c t N
  let S := adjoint (G k D N)
  let x := row g f D c t Y l u
  have b : ⟪l,l⟫_ℂ = ⟪V,x⟫_ℂ - (⟪T V,T Y⟫_ℂ + ⟪S V,d⟫_ℂ) := by
    unfold x T S d
    rw [row_pair,show L g f N m V = l from LR h p' _,add_sub_cancel_left]
  have e : W k D c t V ≤ H B * ‖l‖ := lift_field h p' a l
  have q : ‖T V‖ ≤ H B * ‖l‖ := by
    change ‖V‖ + ‖T V‖ + ‖S V‖ ≤ _ at e
    linarith only [e,norm_nonneg V,norm_nonneg (S V)]
  have z : ‖S V‖ ≤ H B * ‖l‖ := by
    change ‖V‖ + ‖T V‖ + ‖S V‖ ≤ _ at e
    linarith only [e,norm_nonneg V,norm_nonneg (T V)]
  apply cancel_square (mul_nonneg (H_nonneg B) (by positivity))
  rw [← norm_self,b]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (r V) ((norm_add_le _ _).trans
    (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))).trans
  change _ ≤ ‖l‖ * (H B * (X+‖T Y‖+‖d‖))
  linarith only [mul_le_mul_of_nonneg_right e hx,
    mul_le_mul_of_nonneg_right q (norm_nonneg (T Y)),mul_le_mul_of_nonneg_right z (norm_nonneg d)]

theorem work_identity (g f : AxisMap k) (D : ℂ) (c t : ℝ)
    (Y : Fields N) (l : Fields m) (u : Nodes m) :
    let d := residual g f D Y u
    let v := A k D c t N Y
    ⟪v,v⟫_ℂ + ⟪d,d⟫_ℂ =
      ⟪Y,row g f D c t Y l u⟫_ℂ - ⟪L g f N m Y,l⟫_ℂ + ⟪u,-M g f N m d⟫_ℂ := by
  intro d v
  have q : ⟪d,d⟫_ℂ = ⟪adjoint (G k D N) Y,d⟫_ℂ - ⟪u,M g f N m d⟫_ℂ := by
    conv_lhs => lhs; unfold d residual
    rw [inner_sub_left,adjoint_inner_left (M g f N m)]
  rw [q,row_pair,inner_neg_right]
  unfold v d
  abel

theorem norm_sum_self {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (v : E) (u : F) :
    ‖⟪v,v⟫_ℂ + ⟪u,u⟫_ℂ‖ = ‖v‖^2 + ‖u‖^2 := by
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  change ‖(‖v‖:ℂ)^2 + (‖u‖:ℂ)^2‖ = _
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]

end KSVacuum.Uneven.Slab
