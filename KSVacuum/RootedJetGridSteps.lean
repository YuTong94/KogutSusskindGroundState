import KSVacuum.RootedJetGridHistory
import KSVacuum.VarianceSymmetryHistoryRun

/-!
# Assembling the two one-step estimates on a common physical trajectory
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

def Spacings (z : ℕ → ℝ) : Prop :=
  ∀ i, ∀ e : i < n, z (i+1) = (t.move i e).k * z i

include p q z₀ u cap r₀ a room ready in
theorem history (s : t.Spacings z) :
    t.HistorySteps α A ρ z (t.lists α A G) (t.scalars α A G z) (t.charges α A ρ) :=
  ⟨s,t.history_steps p q z₀ u cap r₀ a room ready⟩

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
