import KSVacuum.MicroHeatSpectral

/-!
# Single-coordinate survival after a bounded oscillation of the weight
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Survival
open Quadrature.Hopf

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω] [Nonempty Ω]

/-- The relative bound is applied at a minimizer with every other link fixed.
No global lower bound on the full tilted density is needed. -/
theorem tilted (μ : Measure Ω) [IsFiniteMeasure μ] {D : Set Ω} (hD : MeasurableSet D)
    {W d : Ω → ℝ} (w : Continuous W) (f : Continuous d)
    (hw : ∀ z, 0 ≤ W z) (hd : ∀ z, 0 ≤ d z)
    {L ξ : ℝ} (p : 0 ≤ L) (h : 0 ≤ ξ)
    (osc : ∀ x y, W x ≤ L * W y)
    (tail : (∫ x in Dᶜ, d x ∂μ) ≤ ξ * ∫ x, d x ∂μ) :
    (1 - L * ξ) * (∫ x, W x * d x ∂μ) ≤ ∫ x in D, W x * d x ∂μ := by
  obtain ⟨a,_,e⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty w.continuousOn
  have i : Integrable d μ := int_compact f
  have j : Integrable (fun x => W x * d x) μ := int_compact (w.mul f)
  have low : W a * (∫ x, d x ∂μ) ≤ ∫ x, W x * d x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (i.const_mul _) j
      (fun z => mul_le_mul_of_nonneg_right (e (Set.mem_univ z)) (hd z))
  have high : (∫ x in Dᶜ, W x * d x ∂μ) ≤ (L * W a) * ∫ x in Dᶜ, d x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono j.integrableOn (i.integrableOn.const_mul _)
      (fun z => mul_le_mul_of_nonneg_right (osc z a) (hd z))
  have bound := high.trans (mul_le_mul_of_nonneg_left tail (mul_nonneg p (hw a)))
  have c := mul_le_mul_of_nonneg_left low (mul_nonneg p h)
  linarith only [bound,c,integral_add_compl hD j]

end Survival

end KSVacuum.Physical.PW.Micro
