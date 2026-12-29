import KSVacuum.CoverKernelReflectMarked
import KSVacuum.CoverKernelReflectBoxLimit
import KSVacuum.RegularUpperPressurePositive

/-!
# Real probability of a closed-tile event as a normalized marked mass
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
open scoped ENNReal
namespace MicroSlice
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T] {a s : ℝ}

def sampleLaw (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] (a s : ℝ) :=
  (∫⁻ U, density (kernelLimit a s spatialPotential) U
    ∂product probability (Edge N M T))⁻¹ •
      boxMeasure T (kernelLimit a s (@spatialPotential N M _ _))

theorem sampleLaw_value (E : Set (Edge N M T → GroupQ)) :
    (sampleLaw N M T a s).real E =
      (boxMeasure T (kernelLimit a s spatialPotential)).real E / Z N M T a s := by
  rw [sampleLaw,measureReal_def,_root_.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,measureReal_def,Z,div_eq_mul_inv,mul_comm]

variable (ha : 0 < a) (hs : 0 < s) (h : 36*(a*s) ≤ 1)
include ha hs h

theorem sample_probability :
    IsProbabilityMeasure (sampleLaw N M T a s) := by
  have z := Z_positive N M T ha hs h
  unfold Z at z
  obtain ⟨p,q⟩ := ENNReal.toReal_pos_iff.mp z
  constructor
  rw [sampleLaw,_root_.smul_apply,smul_eq_mul,boxMeasure,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel p.ne' q.ne

theorem sample_indicator {E : Set (Edge N M T → GroupQ)} (e : MeasurableSet E) :
    (sampleLaw N M T a s).real E =
      markedMass (kernelLimit a s spatialPotential) (E.indicator fun _ => 1) / Z N M T a s := by
  rw [sampleLaw_value, box_real e (spatial_continuous ha hs h)
    (fun A B => (spatial_positive ha hs h A B).le),markedMass,← integral_indicator e]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  by_cases z : U ∈ E <;> simp [z]

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
