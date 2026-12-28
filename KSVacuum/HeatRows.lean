import KSVacuum.HeatExpansion

/-!
# The square-integrable kernel of a summable spectral multiplier

The row series converges in L² with values in L². All statements are
independent of the representatives chosen for the scalar eigenmodes.
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open scoped InnerProductSpace
namespace KSVacuum.Transfer

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Expansion
variable (e : Expansion μ)

abbrev RowSpace (μ : Measure Ω) := Lp (Space μ) 2 μ

def square (v : Space μ) : RowSpace μ :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).compLp v

theorem square_ae (v : Space μ) : ∀ᵐ x ∂μ, square v x = v x • v :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).coeFn_compLp v

theorem square_inner (v w : Space μ) :
    ⟪square v,square w⟫_ℝ = ⟪v,w⟫_ℝ ^ 2 := by
  conv_rhs => rw [sq]; lhs; rw [L2.inner_def]
  rw [L2.inner_def,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [square_ae v,square_ae w] with x h k
  rw [h,k,real_inner_smul_left,real_inner_smul_right,Real.inner_apply]
  ring

theorem square_norm_unit {v : Space μ} (h : ‖v‖ = 1) : ‖square v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,square_inner,real_inner_self_eq_norm_sq,h,one_pow,one_pow]

def row : RowSpace μ := ∑' i, e.a i • square (e.b i)

theorem row_sum : HasSum (fun i => e.a i • square (e.b i)) e.row := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded e.sum
  intro i
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (e.pos i),square_norm_unit
    (e.orth.norm_eq_one _),mul_one]

theorem row_coefficient (i : ℕ) : ⟪square (e.b i),e.row⟫_ℝ = e.a i := by
  apply ((innerSL ℝ (square (e.b i))).hasSum e.row_sum).unique
  apply (hasSum_ite_eq i (e.a i)).congr_fun
  intro j
  rw [innerSL_apply_apply,real_inner_smul_right,square_inner,orthonormal_iff_ite.mp e.orth]
  by_cases h : j = i <;> simp [h,Ne.symm]

theorem row_weight : HasSum (fun i => e.a i ^2) (‖e.row‖^2) := by
  rw [← real_inner_self_eq_norm_sq]
  apply ((innerSL ℝ e.row).hasSum e.row_sum).congr_fun
  intro i
  rw [innerSL_apply_apply,real_inner_smul_right,real_inner_comm,e.row_coefficient,sq]

def evaluate (v : Space μ) : RowSpace μ →L[ℝ] Space μ :=
  ContinuousLinearMap.compLpL 2 _ (innerSL ℝ v)

theorem eval_ae (v : Space μ) (r : RowSpace μ) :
    ∀ᵐ x ∂μ, evaluate v r x = ⟪r x,v⟫_ℝ := by
  filter_upwards [(innerSL ℝ v).coeFn_compLp r] with x h
  exact h.trans (real_inner_comm (r x) v)

theorem eval_square (v w : Space μ) : evaluate v (square w) = ⟪w,v⟫_ℝ • w := by
  apply Lp.ext
  filter_upwards [eval_ae v (square w),square_ae w,Lp.coeFn_smul (⟪w,v⟫_ℝ) w] with x h k t
  rw [h,k,t,Pi.smul_apply,smul_eq_mul,real_inner_smul_left,mul_comm]

theorem eval_row (v : Space μ) : e.op v = evaluate v e.row := by
  apply (e.series v).unique
  apply ((evaluate v).hasSum e.row_sum).congr_fun
  intro i
  rw [map_smul,eval_square,smul_smul]

theorem action (v : Space μ) : ⇑(e.op v) =ᵐ[μ] fun x => ⟪e.row x,v⟫_ℝ := by
  rw [e.eval_row]
  exact eval_ae _ _

end Expansion
end KSVacuum.Transfer
