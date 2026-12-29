import KSVacuum.MicroHeatCasimir
import KSVacuum.MicroHeatAverage
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Heat equation on twice continuously angular differentiable tests
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {f : GroupQ → ℝ} (hf : LinkSmooth f)
include hf

theorem LinkSmooth.coefficient (n : ℕ) (p : GroupQ) :
    shellAverage n p (fun q => lapOne f q / 2) =
      -(Test.weight n / 2) * shellAverage n p f := by
  obtain ⟨a,b⟩ := shell_casimir n p
  unfold shellAverage
  simp_rw [← mul_div_assoc]
  rw [integral_div,← a.green hf,b]
  simp_rw [mul_assoc (-Test.weight n)]
  rw [integral_const_mul]
  ring

theorem LinkSmooth.shell_derivative (n : ℕ) (p : GroupQ) (s : ℝ) :
    HasDerivAt (fun u => damping u n * shellAverage n p f)
      (damping s n * shellAverage n p (fun q => lapOne f q / 2)) s := by
  rw [hf.coefficient]
  have h : HasDerivAt (fun x => -x * (Test.weight n/2)) (-1 * (Test.weight n/2)) s :=
    (hasDerivAt_id' s).neg.mul_const _
  simpa only [damping,neg_one_mul,mul_assoc] using h.exp.mul_const (shellAverage n p f)

/-- The fixed positive time calculation uses the heat series on the second derivatives
of the test function. Thus the differentiation needs only the original spectral envelope. -/
theorem LinkSmooth.heat_derivative (p : GroupQ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => heatAverage u p f)
      (heatAverage t p (fun q => lapOne f q / 2)) t := by
  let g := fun q => lapOne f q / 2
  have hg : Continuous g := hf.lap.div_const 2
  have m : t ∈ Set.Ioi (t/2) := half_lt_self ht
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun n s => damping s n * shellAverage n p f)
    (g' := fun n s => damping s n * shellAverage n p g)
    ((envelope_summable (half_pos ht)).mul_right (∫ q, ‖g q‖ ∂probability)) isOpen_Ioi
    isPreconnected_Ioi (fun n s _ => hf.shell_derivative n p s)
    (fun n s l => shellAverage_bound hg (half_pos ht) (le_of_lt l) p n) m
    (heatAverage_sum hf.continuous ht p).summable m
  rw [← (heatAverage_sum hg ht p).tsum_eq]
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu
  exact (heatAverage_sum hf.continuous hu p).tsum_eq.symm

end KSVacuum.Physical.PW.Micro
