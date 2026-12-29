import KSVacuum.RegularUpperTailFace
import KSVacuum.RegularUpperWindow

/-!
# Probability data entering the uniform-grid recursion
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

variable {δ κ P V₀ : ℝ} {D₀ : ℕ → ℝ}

namespace GridRun
variable (t : GridRun X Y c B β n)
  {ν : Measure (t.level 0).Links} [IsFiniteMeasure ν]
  {D : Set (t.level 0).Links}

/-- The output of the bounded-step lemma, in real probability units. -/
def ShortFailure (ν : Measure (t.level 0).Links) (z : ℕ → ℝ) (ρ δ : ℝ) (r : ℕ) :=
  ∀ i, ∀ b : i ≤ n, ∀ D : Set (t.level 0).Links,
    (∀ x ∈ D, (t.level i).many ρ (z i) (t.historyField i b x)) →
    ν.real (D ∩ t.earlier z ρ r i b) ≤
      exp (-δ * (t.level i).tiles * z i ^ (-Scales.q))

/-- A full failure of a maximizing tiling at each level. The exceptional
block estimate retains the earlier face and all but eight current tiles. -/
structure ReflectedFailures (ν : Measure (t.level 0).Links)
    (z : ℕ → ℝ) (ρ : ℝ) (r : ℕ) (J : ℕ → ℕ)
    (P : ℕ → ℝ) (D : ℕ → Set (t.level 0).Links) : Prop where
  count : ∀ i, i ≤ n → (J i : ℝ) = (t.level i).tiles
  large : ∀ i, i ≤ n → 8 ≤ J i
  nonneg : ∀ i, i ≤ n → 0 ≤ P i
  full : ∀ i, i ≤ n → ν.real (D i) = P i ^ J i
  many : ∀ i, ∀ b : i ≤ n, ∀ x ∈ D i, (t.level i).many ρ (z i) (t.historyField i b x)
  single : ∀ i, ∀ b : i ≤ n, ∀ f, ν.real (t.failed z ρ i b f) ≤ P i
  exception : ∀ i, i ≤ n → r < i → ∀ j, ∀ b : j ≤ n, j ≤ i-r → ∀ f,
    ν.real (D i ∩ t.failed z ρ j b f) ≤ P i ^ (J i - 8) * P j

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
