import KSVacuum.ProductTrace

/-!
# Trace testing by a half-time heat row

Testing a bounded operator against the heat trace can be written as a
diagonal integral over a nonnegative row. This permits order comparison
without assuming the two operators commute.
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open scoped InnerProductSpace
namespace KSVacuum.Transfer
open Insertion
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Expansion
variable (e : Expansion μ) (B W : Space μ →L[ℝ] Space μ)

def test := ∑' i, e.a i * ⟪e.b i,B (e.b i)⟫_ℝ

theorem test_sum :
    HasSum (fun i => e.a i * ⟪e.b i,B (e.b i)⟫_ℝ) (e.test B) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (e.sum.mul_right ‖B‖)
  intro i
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (e.pos _)]
  apply mul_le_mul_of_nonneg_left _ (e.pos i)
  apply (norm_inner_le_norm _ _).trans
  rw [e.orth.norm_eq_one,one_mul]
  exact (B.le_opNorm _).trans_eq (by rw [e.orth.norm_eq_one,mul_one])

def liftOp (B : Space μ →L[ℝ] Space μ) : RowSpace μ →L[ℝ] RowSpace μ :=
  ContinuousLinearMap.compLpL 2 _ B

theorem lift_value (r : RowSpace μ) : ∀ᵐ x ∂μ, liftOp B r x = B (r x) :=
  B.coeFn_compLp r

theorem lift_square (v w : Space μ) :
    ⟪square v,liftOp B (square w)⟫_ℝ = ⟪v,w⟫_ℝ * ⟪v,B w⟫_ℝ := by
  conv_rhs => lhs; rw [L2.inner_def]
  rw [L2.inner_def,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [square_ae v,square_ae w,lift_value B (square w)] with x a b c
  rw [a,c,b,map_smul,real_inner_smul_left,real_inner_smul_right,Real.inner_apply]
  ring

theorem lift_entry (i : ℕ) :
    ⟪square (e.b i),liftOp B e.row⟫_ℝ = e.a i * ⟪e.b i,B (e.b i)⟫_ℝ := by
  apply ((innerSL ℝ (square (e.b i))).hasSum ((liftOp B).hasSum e.row_sum)).unique
  apply (hasSum_ite_eq i (e.a i * ⟪e.b i,B (e.b i)⟫_ℝ)).congr_fun
  intro j
  rw [innerSL_apply_apply,map_smul,real_inner_smul_right,lift_square,orthonormal_iff_ite.mp e.orth]
  by_cases h : j = i <;> simp [h,Ne.symm]

theorem diagonal_sum :
    HasSum (fun i => e.a i ^ 2 * ⟪e.b i,B (e.b i)⟫_ℝ)
      ⟪e.row,liftOp B e.row⟫_ℝ := by
  rw [real_inner_comm]
  apply ((innerSL ℝ (liftOp B e.row)).hasSum e.row_sum).congr_fun
  intro i
  rw [innerSL_apply_apply,real_inner_smul_right,real_inner_comm (square (e.b i)),e.lift_entry,sq,mul_assoc]

theorem diagonal_integral :
    ⟪e.row,liftOp B e.row⟫_ℝ = ∫ x, ⟪e.row x,B (e.row x)⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((lift_value B e.row).mono (fun _ h => by dsimp only; rw [h]))

theorem diagonal_integrable : Integrable (fun x => ⟪e.row x,B (e.row x)⟫_ℝ) μ :=
  (L2.integrable_inner (𝕜 := ℝ) e.row (liftOp B e.row)).congr
    ((lift_value B e.row).mono (fun _ h => by dsimp only; rw [h]))

end Expansion
end KSVacuum.Transfer
