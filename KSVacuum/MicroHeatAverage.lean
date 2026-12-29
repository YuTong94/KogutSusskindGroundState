import KSVacuum.MicroHeatSemigroup

/-!
# Uniform summability of the heat operator on continuous real tests
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar Quadrature.Hopf

def heatAverage (t : ℝ) (p : GroupQ) (f : GroupQ → ℝ) :=
  ∫ q, oneLink t p q*f q ∂probability

def shellAverage (n : ℕ) (p : GroupQ) (f : GroupQ → ℝ) :=
  ∫ q, (shell n p q).re*f q ∂probability

variable {t s : ℝ} {f : GroupQ → ℝ} (hf : Continuous f)
include hf

theorem heatAverage_sum (ht : 0 < t) (p : GroupQ) :
    HasSum (fun n => damping t n * shellAverage n p f) (heatAverage t p f) := by
  apply Complex.hasSum_ofReal.mp
  simp only [heatAverage,shellAverage,Complex.ofReal_mul,← integral_complex_ofReal,shell_real]
  exact test_sum ht p (Complex.continuous_ofReal.comp hf)

theorem shellAverage_bound (ht : 0 < t) (h : t ≤ s) (p : GroupQ) (n : ℕ) :
    ‖damping s n * shellAverage n p f‖ ≤
      envelope t n * ∫ q, ‖f q‖ ∂probability := by
  rw [shellAverage,← integral_const_mul,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((int_compact hf.norm).const_mul _)
  filter_upwards with q
  rw [← mul_assoc,shell_angular,← mul_assoc,norm_mul]
  exact mul_le_mul_of_nonneg_right (radialTerm_bound ht.le h _ n) (norm_nonneg _)

end KSVacuum.Physical.PW.Micro
