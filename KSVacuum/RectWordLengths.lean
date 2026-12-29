import KSVacuum.RectWordDetour

/-!
# Positive and negative spans between consecutive actual anchors
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

namespace Mesh
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (i : Fin 3)

def span : ℕ := ![P.east.length v.1,P.north.length v.2.1,P.time.length v.2.2] i

def other (v : Vert n m l) (p : Port) :=
  if p.2 then v - step p.1 else v + step p.1

def travel (p : Port) : ℤ :=
  if p.2 then -(P.span (v - step p.1) p.1 : ℤ) else P.span v p.1

theorem span_bounds : k ≤ P.span v i ∧ P.span v i ≤ k+1 := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · exact P.east.limits _
  · exact P.north.limits _
  exact P.time.limits _

theorem span_pos : 0 < P.span v i := by
  have a := (P.span_bounds v i).1
  have := P.east.large
  omega

theorem travel_sign (p : Port) : polarity (P.travel v p) = p.2 := by
  rcases p with ⟨i,b⟩
  cases b
  · simp [polarity,travel]
  simp [polarity,travel,P.span_pos]

theorem other_white (s : P.Star) (p : Port) : P.black (other s.val p) = false := by
  rcases p with ⟨i,b⟩
  cases b
  · exact P.adjacent _ _ s.property
  have h := P.opposite (s.val - step i) i
  rw [sub_add_cancel,s.property] at h
  simpa [other] using h.symm

variable [NeZero n] [NeZero m] [NeZero l]

theorem reaches : shiftAt (P.anchor v) i (P.span v i) = P.anchor (v + step i) := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [move_x]
    simp [span,step,anchor,Partition.cross]
  · rw [move_y]
    simp [span,step,anchor,Partition.cross]
  rw [move_t]
  simp [span,step,anchor,Partition.cross]

theorem destination (p : Port) :
    shiftAt (P.anchor v) p.1 (P.travel v p) = P.anchor (other v p) := by
  rcases p with ⟨i,b⟩
  cases b
  · exact P.reaches v i
  have h := P.reaches (v-step i) i
  rw [sub_add_cancel] at h
  change shiftAt (P.anchor v) i (-(P.span (v-step i) i:ℤ)) = _
  rw [← h,shift_sum,add_neg_cancel,shift_zero]
  rfl

end Mesh

end KSVacuum.Haar.Forest.Rect
