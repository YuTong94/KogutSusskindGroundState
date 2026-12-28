import KSVacuum.HopfMix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The averaged derivative of a test function along a mixing orbit vanishes
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem unit_integral (f : ℝ → E) : (∫ t : I, f t) = ∫ x in (0:ℝ)..1, f x := by
  rw [unitInterval.measurePreserving_subtypeVal.integral_comp
    unitInterval.measurableEmbedding_subtypeVal,intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

omit [NormedSpace ℝ E] in
theorem int_compact {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem invariant (i : Bool) (f g : GroupQ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ q x, HasDerivAt (fun y => f (mix i y*q)) (g (mix i x*q)) x) :
    ∫ q, g q ∂probability = 0 := by
  have p (q : GroupQ) :
      (∫ x : I, g (mix i x*q)) = f (mix i 1*q) - f q := by
    rw [unit_integral (fun x => g (mix i x*q))]
    have k : Continuous (fun x => g (mix i x*q)) := hg.comp ((continuous_mix i).mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h q x)
      (k.intervalIntegrable _ _),mix_zero,one_mul]
  have k : Integrable (Function.uncurry (fun (q : GroupQ) (x : I) => g (mix i x*q)))
      (probability.prod volume) := by
    apply int_compact
    exact hg.comp (((continuous_mix i).comp
      (continuous_subtypeVal.comp continuous_snd)).mul continuous_fst)
  have e := integral_integral_swap k
  simp_rw [p,integral_mul_left_eq_self g] at e
  have m : Continuous (fun q => f (mix i 1*q)) := hf.comp (continuous_const.mul continuous_id)
  rw [integral_sub (int_compact m) (int_compact hf),
    integral_mul_left_eq_self,sub_self,integral_const,probReal_univ,one_smul] at e
  exact e.symm

end KSVacuum.Quadrature.Hopf
