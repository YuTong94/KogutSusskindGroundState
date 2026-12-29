import KSVacuum.RegularUpperDeviations
import KSVacuum.RegularActionMoment

/-!
# Boundedly many block steps from a physical restricted moment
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
variable {t : GridRun X Y c B β n} (s : t.WithMoments G α A ρ z)
  (u : t.Uses W) (b : i ≤ n)
  {φ : (t.level 0).Links → ℝ≥0∞} (m : Measurable φ) (d : 0 ≤ H)
  (start : ∀ x ∈ (t.level 0).good ρ (z 0), φ x ≠ ⊤ ∧ 0 < (φ x).toReal ∧
    |log (φ x).toReal - (R - (t.level 0).energy G (z 0) x)| ≤ H * (t.level 0).sites * z 0 ^ 4)
include s u m d start

/-- The short-range estimate with the actual regular-history law at the earlier level. -/
theorem WithMoments.bounded_steps (hρ : 0 < ρ) (p : 0 < B)
    (c₀ : ShortReady W r ρ (momentExponent B) (momentBudget W α A B β ρ H) (z i))
    {D : Set (t.level 0).Links}
    (forced : ∀ x ∈ D, (t.level i).many ρ (z i) (t.historyField i b x)) :
    (t.level 0).law φ (D ∩ t.passes z ρ (i - r) ((Nat.sub_le i r).trans b)) ≤
      historyExp (-(tileGain W r ρ (momentExponent B) / 2) * (t.level i).tiles *
        z i ^ (-Scales.q)) :=
  t.deviations u s.iterates.steps.spacing s.initial (Nat.sub_le i r) b (by omega)
    hρ (momentExponent_pos p) c₀ forced (t.passes_measurable _ _ _)
    (s.restricted u _ m d start)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
