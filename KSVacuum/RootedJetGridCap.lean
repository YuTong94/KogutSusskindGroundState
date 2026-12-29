import KSVacuum.RootedJetGridPrice
import KSVacuum.RootedJetGridSteps

/-!
# A single coefficient cap independent of the number of grids and all three counts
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

def spanConstant (B β α : ℝ) := max 9 (rowBase (PeriodicGrid.cost29 B β) α)

def uniformCap (W : Finset (Σ k : ℕ, Window k)) (α B β D : ℝ) :=
  Local.Ladder.cap (spanConstant B β α) α 0 (windowPrice W α B β D) 55

theorem uniformCap_nonneg : 0 ≤ uniformCap W α B β D :=
  (Local.Ladder.cap_lower _ _ _ _ _).1

namespace GridRun
variable (cap : uniformCap W α B β D ≤ A)
include p q uses slow adm cap a

include sz in
theorem uniform_lists (b : i ≤ n) : t.Valid G α A i :=
  t.valid p q (le_max_right 9 _) (le_max_left ..) sz cap (t.prices p uses slow sz adm) a b

theorem uniform_steps {z : ℕ → ℝ} (s : t.Spacings z)
    (room : ∀ i, ∀ e : i < n, (t.move i e).Room α A (z i))
    (ready : ∀ i, ∀ e : i < n, HistoryReady (t.move i e).w α A B β ρ (z i)) :
    t.HistorySteps α A ρ z (t.lists α A G) (t.scalars α A G z) (t.charges α A ρ) :=
  t.history p q (le_max_right 9 _) (le_max_left ..) cap (t.prices p uses slow (t.fits room) adm)
    a room ready s

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
