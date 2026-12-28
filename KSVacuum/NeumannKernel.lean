import KSVacuum.NeumannDensity
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# A Markov kernel for arbitrary pins, with an exact disintegration identity
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

variable (p : I → Prop) [DecidablePred p]

open ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace Box
variable [Fintype I] (B : Box I) (U : Fn I)

def condDensity (x : Pins p → ℝ) (y : Free p → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (boltz U (join p x y) / B.partialIntegral p (boltz U) x)

theorem cond_measurable : Measurable (Function.uncurry (B.condDensity p U)) :=
  (((boltz U).continuous.comp (continuous_join p)).measurable.div
    ((B.partialIntegral p (boltz U)).continuous.measurable.comp measurable_fst)).ennreal_ofReal

def given : Kernel (Pins p → ℝ) (Free p → ℝ) :=
  (Kernel.const _ (B.rest p).μ).withDensity (B.condDensity p U)

theorem given_eq (x : Pins p → ℝ) : B.given p U x = (B.rest p).law (sectionFree p x U) := by
  rw [given, Kernel.withDensity_apply _ (B.cond_measurable p U), Kernel.const_apply]
  rfl

instance markov : IsMarkovKernel (B.given p U) where
  isProbabilityMeasure x := by rw [B.given_eq p U x]; infer_instance

theorem cancel_density (z : (Pins p → ℝ) × (Free p → ℝ)) :
    ENNReal.ofReal (B.marginalDensity p U z.1) * B.condDensity p U z.1 z.2 =
      ENNReal.ofReal (boltz U ((Neumann.split p).symm z) / B.Z U) := by
  rw [condDensity, ← ENNReal.ofReal_mul (B.marginal_pos p U z.1).le,
    marginal_value, split_join]
  congr 1
  change (B.rest p).Z (sectionFree p z.1 U) / B.Z U *
    (_ / (B.rest p).Z (sectionFree p z.1 U)) = _
  have e := (B.rest p).Z_pos (sectionFree p z.1 U)
  have f := B.Z_pos U
  field_simp

theorem disintegrate : (B.law U).map (Neumann.split p) =
    ((B.law U).map (project p)) ⊗ₘ (B.given p U) := by
  have m := (B.marginalDensity p U).continuous.measurable.ennreal_ofReal
  have a : IsSFiniteKernel (B.given p U) := inferInstance
  unfold given at a
  rw [B.marginal_law p U, given, Measure.withDensity_compProd_withDensity m
    (B.cond_measurable p U), Measure.compProd_const]
  simp_rw [B.cancel_density p U]
  rw [← (B.law_split p).map_eq]
  ext s hs
  have d := (Neumann.split p).measurable
  have meas : Measurable (fun z => ENNReal.ofReal (boltz U ((Neumann.split p).symm z) / B.Z U)) :=
    (((boltz U).continuous.measurable.comp (Neumann.split p).symm.measurable).div_const _).ennreal_ofReal
  rw [Measure.map_apply d hs, withDensity_apply _ hs, setLIntegral_map hs meas d,
    law, tilted_apply' _ _ (d hs)]
  simp only [MeasurableEquiv.symm_apply_apply]
  rfl

end Box

end KSVacuum.Neumann
