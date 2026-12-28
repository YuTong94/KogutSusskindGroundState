import KSVacuum.KernelRows

/-!
# Spectral multipliers on a closed subspace of real L²

The operator acts on the full space by zero on the orthogonal complement.
The basis may therefore incorporate projection onto gauge invariants.
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open scoped InnerProductSpace
namespace KSVacuum.Transfer

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

structure Expansion (μ : Measure Ω) where
  b : ℕ → Space μ
  orth : Orthonormal ℝ b
  a : ℕ → ℝ
  pos : ∀ i, 0 ≤ a i
  sum : Summable a

namespace Expansion
variable (e : Expansion μ)

def op : Space μ →L[ℝ] Space μ := ∑' i, e.a i • rankOne ℝ (e.b i) (e.b i)

theorem converges : HasSum (fun i => e.a i • rankOne ℝ (e.b i) (e.b i)) e.op := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded e.sum
  intro i
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (e.pos _),norm_rankOne,
    e.orth.norm_eq_one,one_mul,mul_one]

theorem series (v : Space μ) :
    HasSum (fun i => (e.a i * ⟪e.b i,v⟫_ℝ) • e.b i) (e.op v) := by
  have k := (ContinuousLinearMap.apply ℝ _ v).hasSum e.converges
  apply k.congr_fun
  intro i
  change _ = e.a i • (rankOne ℝ (e.b i) (e.b i) v)
  rw [rankOne_apply,smul_smul]

theorem pairing (v w : Space μ) :
    HasSum (fun i => e.a i * (⟪e.b i,v⟫_ℝ * ⟪e.b i,w⟫_ℝ)) ⟪e.op v,w⟫_ℝ := by
  rw [real_inner_comm]
  apply ((innerSL ℝ w).hasSum (e.series v)).congr_fun
  intro i
  rw [innerSL_apply_apply,real_inner_smul_right,real_inner_comm w,mul_assoc]

theorem symmetric (v w : Space μ) : ⟪e.op v,w⟫_ℝ = ⟪v,e.op w⟫_ℝ := by
  rw [real_inner_comm (e.op w) v]
  apply (e.pairing v w).unique
  exact (e.pairing w v).congr_fun fun i => by rw [mul_comm (⟪_,w⟫_ℝ)]

theorem eigen (i : ℕ) : e.op (e.b i) = e.a i • e.b i := by
  apply (e.series (e.b i)).unique
  apply (hasSum_ite_eq i (e.a i • e.b i)).congr_fun
  intro j
  rw [orthonormal_iff_ite.mp e.orth]
  by_cases h : j = i <;> simp [h]

theorem coefficient (i : ℕ) (v : Space μ) :
    ⟪e.b i,e.op v⟫_ℝ = e.a i * ⟪e.b i,v⟫_ℝ := by
  rw [← e.symmetric,e.eigen,real_inner_smul_left]

theorem square_norm (v : Space μ) :
    HasSum (fun i => e.a i ^2 * ‖⟪e.b i,v⟫_ℝ‖^2) (‖e.op v‖^2) := by
  rw [← real_inner_self_eq_norm_sq]
  apply (e.pairing v (e.op v)).congr_fun
  intro i
  rw [e.coefficient,Real.norm_eq_abs,sq_abs]
  ring

theorem contraction (h : ∀ i, e.a i ≤ 1) : ‖e.op‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine (hasSum_le ?_ (e.square_norm v) (e.orth.inner_products_summable v).hasSum).trans
    (e.orth.tsum_inner_products_le v)
  intro i
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (e.pos i) (h i))

end Expansion
end KSVacuum.Transfer
