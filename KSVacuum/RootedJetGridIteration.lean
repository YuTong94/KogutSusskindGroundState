import KSVacuum.RootedJetGridCap
import KSVacuum.RootedJetGridTracked
import KSVacuum.VarianceSymmetryHistoryLog

/-!
# Uniform rectangular iteration and the restricted terminal density
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {n i j l : ℕ} (t : GridRun X Y c B β n)
open Finset
open Linearized
variable {W : Finset (Σ k : ℕ, Window k)} {ρ τ H : ℝ}
  {U V : GridLevel X Y c B β} (h : GridMove U V)
variable {D : ℝ} {G : Entries} (p : 0 < α)
  (uses : t.Uses W) (slow : ∀ i, ∀ e : i < n, (t.move i e).Slow α)
  (sz : t.Fits α A n) (adm : Series.Admissible G α D)
attribute [local irreducible] flatTensorPrice flatExponent
variable (q : α ≤ β/2/2/2) (a : (t.level 0).Invariant G)
variable {z : ℕ → ℝ} (s : t.Spacings z)
  (room : ∀ i, ∀ e : i < n, (t.move i e).Room α A (z i))
  (ready : ∀ i, ∀ e : i < n, HistoryReady (t.move i e).w α A B β ρ (z i))
  (cap : uniformCap W α B β D ≤ A)
open Real
open scoped ENNReal

namespace GridRun

structure Iterates (G : Entries) (α A ρ : ℝ) (z : ℕ → ℝ) : Prop where
  fits : t.Fits α A n
  valid : ∀ i ≤ n, t.Valid G α A i
  steps : t.HistorySteps α A ρ z (t.lists α A G) (t.scalars α A G z) (t.charges α A ρ)

include p q uses slow adm a s room ready cap in
theorem iterate : t.Iterates G α A ρ z where
  fits := t.fits room
  valid _ e := t.uniform_lists p uses slow (t.fits room) adm q a cap e
  steps := t.uniform_steps p uses slow adm q a cap s room ready

variable {t} (v : t.Iterates G α A ρ z) (e : i ≤ n)
  {φ : (t.level 0).Links → ℝ≥0∞} (m : Measurable φ)

include v e m

theorem Iterates.pushforward :
    Measure.map (t.historyField i e)
      (((t.level 0).haar.restrict (t.passes z ρ i e)).withDensity φ) =
      (t.level i).haar.withDensity (t.historyDensity z ρ φ i e) :=
  v.steps.history_map m e

include uses in
theorem Iterates.restricted {R H : ℝ} (d : 0 ≤ H) (f : 0 < z 0)
    (start : ∀ x ∈ (t.level 0).good ρ (z 0), φ x ≠ ⊤ ∧ 0 < (φ x).toReal ∧
      |log (φ x).toReal - (R - (t.level 0).energy G (z 0) x)| ≤ H * (t.level 0).sites * z 0 ^ 4) :
    (t.level i).Tracked ρ (z i) (t.lists α A G i) (R + ∑ j ∈ range i, t.scalars α A G z j)
      (4 * (H + windowCharge W α A B β ρ) * (t.level i).sites * z i ^ 4)
      (t.historyDensity z ρ φ i e) :=
  t.density f e uses v.steps m d start

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
