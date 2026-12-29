import KSVacuum.RootedJetGridEquation
import KSVacuum.RootedJetGridSpan

/-!
# Applying the cover rank induction to each initial segment of a physical run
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
  (p : 0 < α) (q : α ≤ β/2/2/2) (z : rowBase (PeriodicGrid.cost29 B β) α ≤ C) (u : 9 ≤ C)
  (sz : t.Fits α A n) (cap : Local.Ladder.cap C α 0 R 55 ≤ A)

/-- The estimate for an individual update uses only the supplied bound
on its argument. The larger budget selects the common local chart. -/
def GridMove.Price (h : GridMove U V) (α A : ℝ) (R : ℕ → ℝ → ℝ) : Prop :=
  ∀ G, U.Invariant G → Series.Admissible G α A →
    ∀ H, 0 ≤ H → Series.Admissible G α H → ∀ j r, r ∈ rowDegrees j →
      Controlled (h.output α A G j r) α (R (Local.rank j r) H)

namespace GridRun

structure Prices (G : Entries) (α A : ℝ) (R : ℕ → ℝ → ℝ) : Prop where
  initial : ∀ j r, r ∈ rowDegrees j → ∀ H, 0 ≤ H → Controlled (G j r) α (R (Local.rank j r) H)
  source : ∀ i, ∀ e : i < n, (t.move i e).Price α A R

def Valid (G : Entries) (α A : ℝ) (i : ℕ) :=
  (t.level i).Invariant (t.lists α A G i) ∧ Series.Admissible (t.lists α A G i) α A

variable (r₀ : t.Prices G α A R) (d : i ≤ n)
  (v : ∀ j < i, t.Valid G α A j)

include p sz r₀ d v in
theorem rankStep :
    RankStep (t.ladder α A) i α R (t.lists α A G) (t.update α A) := by
  constructor
  · exact r₀.initial
  · intro j e o r hr
    have h := lt_of_lt_of_le e d
    have a := v j e
    rw [lists_next t h,step_eq t h,update_eq t h]
    exact (t.move j h).equation p (sz j h h) a.1 a.2 hr
  · intro j e o r hr H hH hG
    have h := lt_of_lt_of_le e d
    have a := v j e
    rw [update_eq t h]
    exact r₀.source j h _ (a.1.truncate o r) (lower_admissible o r a.2) H hH hG o r hr

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
