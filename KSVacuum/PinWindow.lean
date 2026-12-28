import KSVacuum.GibbsLocal
import KSVacuum.CubeMass

/-!
# Conditional regular-child tests after fixing both pin groups
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

open Cube ProbabilityTheory Scales
open scoped ProbabilityTheory

structure Window (ρ : Measure Ω) (A : Set Ω) (L : ℝ) where
  n : ℕ
  r : ℝ
  c : ℝ
  a : ℝ
  pr : 0 < r
  pc : 0 < c
  pa : 0 < a
  small : 2 * tail (c*a^2/8) r ≤ 1/2
  X : ℕ → Ω → ℝ
  m : ℕ → ℝ
  meas : ∀ i < n, Measurable (X i)
  tilt : ∀ i < n, ρ (box (inside X m (width a r)) i) ≠ 0 →
    ∃ z : ℝ, TiltBound (fun ω => X i ω - z)
      (ρ[|box (inside X m (width a r)) i]) (r/c) ∧ |z - m i| ≤ width a r / 4
  good : box (inside X m (width a r)) n ⊆ A
  cost : 4*n*tail (c*a^2/8) r ≤ L

theorem Window.regular [IsProbabilityMeasure ρ] {A : Set Ω} (w : Window ρ A L) :
    discount L ≤ ρ A := by
  have b := cube_mass w.pa w.pr w.pc w.n w.small w.meas w.tilt
  apply le_trans _ (measure_mono w.good)
  rw [discount,ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  exact le_trans (exp_le_exp.mpr (by linarith [w.cost])) b

end KSVacuum.Bands
