import KSVacuum.RootedJetStep
import KSVacuum.RootedJetClosure

/-!
# Closing the cover recursion with estimates on truncated input lists only
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open TreeChart TreeChart.Series Finset
variable {N i j r : ℕ} {α C B : ℝ} {G : Entries} {F : ℕ → Entries}
  {R : ℕ → ℝ → ℝ} {t : CoverLadder} {E : ℕ → Entries → Entries}

theorem lower_slot_symmetry (j r : ℕ) (h : SlotSymmetry G) : SlotSymmetry (lowerEntries j r G) := by
  intro l d u v x I σ
  rw [lowerEntries]
  split
  · exact h l d u v x I σ
  rfl

theorem lower_colour_symmetry (j r : ℕ) (h : LowerSymmetry G) :
    LowerSymmetry (lowerEntries j r G) := by
  intro l u d v
  rw [lowerEntries]
  split
  · exact h l u d v
  intro x I Y g
  simp [colourSum]

theorem through_lower (b : 0 ≤ B) (h : CoverLadder.Through α N F (Local.rank j r) B)
    (e : i ≤ N) : Series.Admissible (lowerEntries j r (F i)) α B := by
  intro l d u v
  rw [lowerEntries]
  split
  · exact h l d u v (by assumption) i e
  exact controlled_zero d α b

def rankSources (G : Entries) (F : ℕ → Entries) (E : ℕ → Entries → Entries) : ℕ → Entries
  | 0 => G
  | i+1 => fun j r => E i (lowerEntries j r (F i)) j r

/-- Each estimate of an inhomogeneous term can use just the earlier entries,
with their own bound. The input bound for the entire list is never assumed. -/
structure RankStep (t : CoverLadder) (N : ℕ) (α : ℝ) (R : ℕ → ℝ → ℝ)
    (F : ℕ → Entries) (E : ℕ → Entries → Entries) : Prop where
  initial : ∀ j r, r ∈ rowDegrees j → ∀ B, 0 ≤ B → Controlled (F 0 j r) α (R (Local.rank j r) B)
  update : ∀ i < N, ∀ j r, r ∈ rowDegrees j →
    F (i+1) j r = (t.step i).diagonal j (F i j r) + E i (lowerEntries j r (F i)) j r
  source : ∀ i < N, ∀ j r, r ∈ rowDegrees j → ∀ B, 0 ≤ B →
    Series.Admissible (lowerEntries j r (F i)) α B →
    Controlled (E i (lowerEntries j r (F i)) j r) α (R (Local.rank j r) B)

theorem RankStep.triangular (s : RankStep t N α R F E) :
    t.Triangular α N F (rankSources (F 0) F E) R := by
  constructor
  · intro j r l e
    exact ⟨rfl,fun i hi => s.update i hi j r (row_mem.mpr ⟨l,e⟩)⟩
  intro j r l e B b h i hi
  have y := row_mem.mpr ⟨l,e⟩
  cases i with
  | zero => exact s.initial j r y B b
  | succ i => exact s.source i hi j r y B b (through_lower b h (by omega))

theorem RankStep.admissible (s : RankStep t N α R F E)
    (u : t.Uniform C α N) (h : 0 ≤ C) (p : 0 < α) (e : i ≤ N) :
    Series.Admissible (F i) α (Local.Ladder.cap C α 0 R 55) :=
  u.closure p h s.triangular e

end KSVacuum.Haar.Forest.Rect.Mesh
