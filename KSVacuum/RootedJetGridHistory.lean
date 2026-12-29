import KSVacuum.RootedJetGridSpacing

/-!
# Uniform one-step history estimates along the actual iterated lists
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
variable {G : Entries} {R : ℕ → ℝ → ℝ} {U V : GridLevel X Y c B β}
  (p : 0 < α) (q : α ≤ β/2/2/2) (z₀ : rowBase (PeriodicGrid.cost29 B β) α ≤ C) (u : 9 ≤ C)
  (sz : t.Fits α A n) (cap : Local.Ladder.cap C α 0 R 55 ≤ A)
variable (r₀ : t.Prices G α A R) (a : (t.level 0).Invariant G)
variable {ρ : ℝ} {z : ℕ → ℝ}
  (room : ∀ i, ∀ e : i < n, (t.move i e).Room α A (z i))
  (ready : ∀ i, ∀ e : i < n, HistoryReady (t.move i e).w α A B β ρ (z i))

namespace GridRun

def scalars (α A : ℝ) (G : Entries) (z : ℕ → ℝ) (i : ℕ) :=
  if e : i < n then (t.move i e).scalar α A (t.lists α A G i) (z i) else 0

def charges (α A ρ : ℝ) (i : ℕ) :=
  if e : i < n then (t.move i e).charge α A ρ else 0

include room

theorem fits : t.Fits α A n := fun i e _ => (room i e).fits

include p q z₀ u cap r₀ a ready in
theorem history_steps (i : ℕ) (e : i < n) :
    (t.move i e).HistoryStep α A ρ (z i) (t.lists α A G i) (t.lists α A G (i+1))
      (t.scalars α A G z i) (t.charges α A ρ i) := by
  have g := t.valid p q z₀ u (t.fits room) cap r₀ a e.le
  rw [t.lists_next e,scalars,charges,dite_eq_left e,dite_eq_left e]
  exact (t.move i e).historyStep (ready i e) (room i e) g.2 g.1.classical g.1.lower
    g.1.periodic.classical g.1.periodic.lower

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
