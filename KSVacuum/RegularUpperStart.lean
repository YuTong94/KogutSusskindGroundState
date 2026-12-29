import KSVacuum.RegularUpperDeviations

/-!
# Unrestricted failure bounds in the first finitely many steps
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

namespace GridRun
variable (t : GridRun X Y c B β n) (u : t.Uses W) (s : t.Spacings z) (p : 0 < z 0)
  (a : j ≤ i) (b : i ≤ n) (l : i ≤ j + r)

include u s p

/-- An unrestricted starting moment needs no passing tests at any of the first levels. -/
theorem from_zero (early : i ≤ r) (hρ : 0 < ρ) (q : 0 < θ)
    (c₀ : ShortReady W r ρ θ H (z i)) {D : Set (t.level 0).Links}
    (forced : ∀ x ∈ D, (t.level i).many ρ (z i) (t.historyField i b x))
    {ν : Measure (t.level 0).Links}
    (m : (∫⁻ x, (t.level 0).tilt θ (z 0) x ∂ν) ≤
      historyExp (H * (t.level 0).sites * log (2 / z 0))) :
    ν D ≤ historyExp (-(tileGain W r ρ θ / 2) * (t.level i).tiles * z i ^ (-Scales.q)) := by
  have e := t.deviations u s p (Nat.zero_le i) b (by simpa using early) hρ q c₀ forced
    MeasurableSet.univ (ν := ν) (by rw [Measure.restrict_univ]; exact m)
  rwa [Set.inter_univ] at e

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
