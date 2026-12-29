import KSVacuum.RootedJetGridRank

/-!
# Uniform budgets and invariants for the iterated physical updates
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
variable (r₀ : t.Prices G α A R) (a : (t.level 0).Invariant G)

namespace GridRun
include p q z u sz cap r₀

theorem budget (d : i ≤ n) (v : ∀ j < i, t.Valid G α A j) :
    Series.Admissible (t.lists α A G i) α A := by
  have b := (Local.Ladder.cap_lower _ _ _ _ _).1.trans cap
  have w := t.uniform p b sz le_rfl p q z u
  have s : (t.ladder α A).Uniform C α i :=
    fun _ _ e h => w _ _ e (h.trans d)
  have g := (t.rankStep p sz r₀ d v).admissible s (by linarith only [u]) p le_rfl
  exact fun j r l h => (g j r l h).increase cap

include a in
theorem valid (d : i ≤ n) : t.Valid G α A i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have f : ∀ j < i, t.Valid G α A j := fun j h => ih j h (le_trans h.le d)
    refine ⟨?_,t.budget p q z u sz cap r₀ d f⟩
    cases i with
    | zero => exact a
    | succ i =>
      have m := f i (Nat.lt_succ_self i)
      rw [t.lists_next d]
      exact (t.move i d).invariant p (sz i d d) m.1 m.2

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
