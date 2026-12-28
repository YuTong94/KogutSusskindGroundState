import KSVacuum.Retention
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Conditional fractions for a restricted path law
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Transfer

variable {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
  {μ : Measure Ω} {ν : Measure T}

namespace Retention

/-- Truncation only fixes a version off the support when the numerator
is a submeasure. -/
def fraction (σ μ : Measure Ω) : Retention Ω where
  w x := min 1 (σ.rnDeriv μ x).toReal
  meas := measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal
  bounds _ := ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩

variable (u : Retention Ω)

theorem integrable (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable u.w μ :=
  (integrable_const (1:ℝ)).mono' u.meas.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [norm_of_nonneg (u.bounds x).1]
    exact (u.bounds x).2)

theorem fraction_test [IsFiniteMeasure μ] {σ : Measure Ω} (h : σ ≤ μ) (A : Set Ω) :
    ∫ x in A, (fraction σ μ).w x ∂μ = σ.real A := by
  let := isFiniteMeasure_of_le μ h
  rw [← Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le h)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_le_one_of_le h)] with x e
  exact min_eq_right ((ENNReal.toReal_mono ENNReal.one_ne_top e).trans_eq ENNReal.toReal_one)

/-- The square of the common row multiplier is bounded by both
one-plane fractions. This works for non-reflection-invariant tests. -/
def common (u v : Retention Ω) : Retention Ω where
  w x := √(min (u.w x) (v.w x))
  meas := (u.meas.min v.meas).sqrt
  bounds x := ⟨sqrt_nonneg _,(sqrt_le_one).mpr ((min_le_left _ _).trans (u.bounds x).2)⟩

theorem common_square (v : Retention Ω) (x : Ω) :
    (common u v).w x ^ 2 = min (u.w x) (v.w x) :=
  sq_sqrt (le_min (u.bounds x).1 (v.bounds x).1)

theorem common_cost [IsFiniteMeasure μ] (v : Retention Ω) :
    (∫ x, u.w x ∂μ) + (∫ x, v.w x ∂μ) - μ.real univ ≤
      ∫ x, (common u v).w x ^ 2 ∂μ := by
  have e := u.integrable μ
  have f := v.integrable μ
  have j : Integrable (fun x => u.w x + v.w x) μ := e.add f
  simp_rw [common_square]
  rw [← integral_add e f,← show (∫ _ : Ω, (1:ℝ) ∂μ) = μ.real univ by simp,
    ← integral_sub j (integrable_const _)]
  refine integral_mono (j.sub (integrable_const _)) (e.inf f) fun x => ?_
  change u.w x + v.w x - 1 ≤ _
  apply le_min <;> linarith [(u.bounds x).2,(v.bounds x).2]

end Retention
end KSVacuum.Transfer
