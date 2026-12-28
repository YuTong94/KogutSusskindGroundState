import KSVacuum.DensityRatio
import KSVacuum.PinLabels
import KSVacuum.RingExtension

/-!
# Log densities with their normalization included

The law can be specified by any integrable positive Gibbs weight.
Together with the conditional law on the first group of pins, the
second marginal specifies the joint density.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

structure PinLaw (μ : Measure I) where
  logp : I → ℝ
  meas : Measurable logp
  int : Integrable (fun x => exp (logp x)) μ
  unit : (∫ x, exp (logp x) ∂μ) = 1

namespace PinLaw

def normalize [NeZero μ] {F : I → ℝ} (h : Measurable F)
    (b : Integrable (fun x => exp (F x)) μ) : PinLaw μ where
  logp x := F x - Cube.logIntegral μ F
  meas := h.sub_const _
  int := by
    simp_rw [exp_sub]
    exact b.div_const _
  unit := by
    simp_rw [exp_sub,Cube.logIntegral,exp_log (integral_exp_pos b)]
    rw [integral_div,div_self (integral_exp_pos b).ne']

variable (p q : PinLaw μ)

def density (i : I) := ENNReal.ofReal (exp (p.logp i))

theorem borel : Measurable p.density := p.meas.exp.ennreal_ofReal

theorem mass : ∫⁻ i, p.density i ∂μ = 1 := by
  unfold density
  rw [← ofReal_integral_eq_lintegral_ofReal p.int (ae_of_all _ fun _ => (exp_pos _).le),
    p.unit,ENNReal.ofReal_one]

/-- Only oscillation of the log ratio needs to be estimated.
Neither partition function needs a quantitative evaluation. -/
def Near (D : ℝ) := ∀ i j, p.logp j - q.logp j ≤ p.logp i - q.logp i + D

theorem ratio (h : p.Near q D) (i : I) : discount D * q.density i ≤ p.density i := by
  have a := Cube.normalized_lower p.int q.int p.unit q.unit i (h i)
  rw [discount,density,density,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

theorem near_of_path
    (h : ∀ i j, ∃ f f' : ℝ → ℝ, f 0 = p.logp i - q.logp i ∧
      f 1 = p.logp j - q.logp j ∧ (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, |f' t| ≤ D)) : p.Near q D := by
  intro i j
  obtain ⟨f,g,a,b,c,e⟩ := h i j
  simpa only [a,b,sub_le_iff_le_add',add_comm] using (le_abs_self _).trans (Cube.segment c e)

end PinLaw
end KSVacuum.Bands
