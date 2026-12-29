import KSVacuum.RegularUpperBoth
import KSVacuum.RegularUpperStart

/-!
# Common small-spacing conditions for all bounded-depth failures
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

open Physical.PW.Micro MicroSlice

def manyRate (W : Finset (Σ k : ℕ, Window k)) (r : ℕ) (ρ c B : ℝ) :=
  min (tileGain W r ρ (momentExponent B) / 2) (tileGain W r ρ (exponent c) / 2)

theorem manyRate_pos (W : Finset (Σ k : ℕ, Window k)) (r : ℕ)
    (hρ : 0 < ρ) (hc : 0 < c) (p : 0 < B) : 0 < manyRate W r ρ c B :=
  lt_min (half_pos (tileGain_pos W r hρ (momentExponent_pos p)))
    (half_pos (tileGain_pos W r hρ (exponent_pos hc)))

def ManyReady (W : Finset (Σ k : ℕ, Window k)) (r : ℕ) (α A B β ρ c H L b : ℝ) :=
  ShortReady W r ρ (momentExponent B) (momentBudget W α A B β ρ H) b ∧
  ShortReady W r ρ (exponent c) (microCost α A B β H L) b

theorem many_small (W : Finset (Σ k : ℕ, Window k)) (r : ℕ)
    (hρ : 0 < ρ) (hc : 0 < c) (p : 0 < B) :
    Weak.small (ManyReady W r α A B β ρ c H L) :=
  (short_small W r _ hρ (momentExponent_pos p)).and (short_small W r _ hρ (exponent_pos hc))

namespace GridRun

def earlier (t : GridRun X Y c B β n) (z : ℕ → ℝ) (ρ : ℝ)
    (r i : ℕ) (b : i ≤ n) :=
  if i ≤ r then Set.univ else t.passes z ρ (i - r) ((Nat.sub_le i r).trans b)

theorem earlier_measurable (t : GridRun X Y c B β n) (b : i ≤ n) :
    MeasurableSet (t.earlier z ρ r i b) := by
  unfold earlier
  split
  · exact MeasurableSet.univ
  exact t.passes_measurable _ _ _

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
