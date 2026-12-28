import KSVacuum.HaarKernel

/-!
# Integrated density with one observed time plane
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

open InnerProductSpace Transfer.Expansion

variable (A : RealSpace N →L[ℝ] RealSpace N) (f : Scalar N)

theorem density_mem :
    MemLp (fun U => f U • A (p.kernel ht U)) 2 (law N) := by
  have h := Lp.memLp (p.kernel ht)
  refine h.of_le_mul (f.continuous.measurable.aestronglyMeasurable.smul
    (A.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable))
    (c := ‖f‖ * ‖A‖) (Eventually.of_forall fun U => ?_)
  rw [norm_smul,mul_assoc]
  exact mul_le_mul (f.norm_coe_le_norm _) (A.le_opNorm _) (norm_nonneg _) (norm_nonneg _)

def tiltedRow (ht : 0 < t) (A : RealSpace N →L[ℝ] RealSpace N) (f : Scalar N) :
    RowSpace (law N) := (p.density_mem ht A f).toLp _

theorem tilted_ae : ∀ᵐ U ∂law N, p.tiltedRow ht A f U = f U • A (p.kernel ht U) :=
  (p.density_mem ht A f).coeFn_toLp

theorem density_entry (v : RealSpace N) :
    ⟪p.tiltedRow ht A f,square v⟫_ℝ =
    ⟪v,A (p.heatOp ht (onReal f v))⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change _ = ⟪ContinuousLinearMap.adjoint A v,(p.heatExpansion ht 0).op (onReal f v)⟫_ℝ
  rw [← Expansion.symmetric,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [p.tilted_ae ht A f,square_ae v,
    (p.heatExpansion ht 0).action (ContinuousLinearMap.adjoint A v),real_value_at f v]
      with U a b c d
  rw [a,b,c,d,real_inner_smul_left,real_inner_smul_right,Real.inner_apply,
    ContinuousLinearMap.adjoint_inner_right]
  change f U * (v U * ⟪A (p.kernel ht U),v⟫_ℝ) =
    ⟪A (p.kernel ht U),v⟫_ℝ * (f U * v U)
  ring

theorem density_test :
    (p.heatExpansion ht 0).test (A * p.heatOp ht * onReal f) =
      ∫ U, f U * ⟪p.kernel ht U,A (p.kernel ht U)⟫_ℝ ∂law N := by
  refine Eq.trans (b := ⟪p.tiltedRow ht A f,p.kernel ht⟫_ℝ) ?_ ?_
  · apply ((p.heatExpansion ht 0).test_sum _).unique
    apply ((innerSL ℝ (p.tiltedRow ht A f)).hasSum (p.heatExpansion ht 0).row_sum).congr_fun
    intro i
    rw [innerSL_apply_apply,real_inner_smul_right,p.density_entry]
    rfl
  · rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [p.tilted_ae ht A f] with U u
    rw [u,real_inner_smul_left,real_inner_comm]

theorem test_multiplier :
    (p.heatExpansion ht 0).test (onReal f) =
      ∫ U, f U * p.density ht U U ∂law N := by
  have tt := p.density_test (half_pos ht) 1 f
  rw [one_mul] at tt
  refine Eq.trans (b := (p.heatExpansion (half_pos ht) 0).test
    (p.heatOp (half_pos ht) * onReal f)) ?_ (tt.trans ?_)
  · apply ((p.heatExpansion ht 0).test_sum _).unique
    apply ((p.heatExpansion (half_pos ht) 0).test_sum _).congr_fun
    intro i
    rw [p.heat_decay,p.heat_decay]
    change decay p.level _ i * ⟪p.basisReal i,onReal f (p.basisReal i)⟫_ℝ =
      decay p.level _ i * ⟪p.basisReal i,p.heatOp (half_pos ht) (onReal f (p.basisReal i))⟫_ℝ
    rw [p.heat_coeff,← mul_assoc,decay,decay,← exp_add,
      show -(t/2)*p.level i + -(t/2)*p.level i = -t*p.level i by ring]
  · apply integral_congr_ae
    filter_upwards [] with U
    rw [p.density_diag,densityRoot,← real_inner_self_eq_norm_sq]
    rfl

end Problem
end KSVacuum.Physical
