import KSVacuum.RankDeterminant
import KSVacuum.WeakGaussianShear

/-!
# The determinant-one map from vertex potentials to oriented tree rows
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume

open scoped ENNReal

variable {H : Type} [Fintype H]

structure Branch (H : Type) [Fintype H] where
  matrix : (H → ℝ) →ₗ[ℝ] (H → ℝ)
  rank : H → ℕ
  sign : H → ℝ
  orient : ∀ i, |sign i| = 1
  rows : Ranked matrix rank sign

namespace Branch
variable (b : Branch H)

theorem determinant : |b.matrix.det| = 1 := by
  rw [b.rows.det,Finset.abs_prod]
  simp [b.orient]

theorem regular : b.matrix.det ≠ 0 := by
  exact abs_pos.mp (b.determinant.symm ▸ (show (0:ℝ) < 1 by norm_num))

def rowsEquiv : (H → ℝ) ≃ᵐ (H → ℝ) :=
  (b.matrix.equivOfDetNeZero b.regular).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

theorem rows_law : MeasurePreserving b.rowsEquiv volume volume := by
  change MeasurePreserving b.matrix volume volume
  refine ⟨b.matrix.continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume b.regular,
      abs_inv,b.determinant,inv_one,ENNReal.ofReal_one,one_smul]

theorem rows_add (x y : H → ℝ) :
    b.rowsEquiv.symm (x+y) = b.rowsEquiv.symm x + b.rowsEquiv.symm y := by
  apply b.rowsEquiv.injective
  have e (v w : H → ℝ) : b.rowsEquiv (v+w) = b.rowsEquiv v + b.rowsEquiv w :=
    map_add b.matrix v w
  rw [e,MeasurableEquiv.apply_symm_apply,MeasurableEquiv.apply_symm_apply,
    MeasurableEquiv.apply_symm_apply]

end Branch

end KSVacuum.QuotientVolume
