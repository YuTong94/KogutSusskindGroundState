import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Velocity integration on the unit time interval in any Banach space
-/

noncomputable section
open MeasureTheory Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {E : Type} [NormedAddCommGroup E]

def extend (f : C(I,E)) (t : ℝ) := f (Set.projIcc 0 1 zero_le_one t)

theorem extend_val (f : C(I,E)) (t : I) : extend f t = f t := by
  rw [extend,Set.projIcc_of_mem zero_le_one t.2]

theorem extend_cont (f : C(I,E)) : Continuous (extend f) :=
  f.continuous.comp continuous_projIcc

variable [NormedSpace ℝ E]

def accum (f : C(I,E)) (t : ℝ) := ∫ s in (0:ℝ)..t, extend f s

theorem accum_init (f : C(I,E)) : accum f 0 = 0 := by simp [accum]

variable [CompleteSpace E]

theorem accum_deriv (f : C(I,E)) (t : ℝ) :
    HasDerivAt (accum f) (extend f t) t :=
  intervalIntegral.integral_hasDerivAt_right ((extend_cont f).intervalIntegrable _ _)
    ((extend_cont f).stronglyMeasurableAtFilter _ _) (extend_cont f).continuousAt

theorem accum_cont (f : C(I,E)) : Continuous (accum f) :=
  continuous_iff_continuousAt.mpr fun t => (accum_deriv f t).continuousAt

def primitive (f : C(I,E)) : C(I,E) :=
  ⟨fun t => accum f t,(accum_cont f).comp continuous_subtypeVal⟩

@[simp] theorem primitive_zero (f : C(I,E)) : primitive f 0 = 0 := accum_init f

theorem primitive_bound (f : C(I,E)) (t : I) :
    ‖primitive f t‖ ≤ ‖f‖ * (t:ℝ) := by
  have h : ∀ s ∈ Set.uIoc (0:ℝ) (t:ℝ), ‖extend f s‖ ≤ ‖f‖ :=
    fun _ _ => f.norm_coe_le_norm _
  change ‖∫ s in (0:ℝ)..(t:ℝ), extend f s‖ ≤ _
  exact (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq
    (by rw [sub_zero,abs_of_nonneg t.2.1])

theorem primitive_norm (f : C(I,E)) : ‖primitive f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    (primitive_bound f t).trans (mul_le_of_le_one_right (norm_nonneg _) t.2.2)

end KSVacuum.Physical.MicroEuler
