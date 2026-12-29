import KSVacuum.RectFillCell

/-!
# The reference child is flat inside each cell and inherits the parent curvature
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {U W : Edge N M T → GroupQ} {δ ε : ℝ}
  (x : Vert N M T) (i j : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)
variable (B : Edge n m l → GroupQ)
namespace Mesh

def reference (e : Edge N M T) :=
  if P.Crosses e.1 e.2 then B (P.parentCell e.1,e.2) else 1

theorem reference_cont : Continuous P.reference := by
  apply continuous_pi
  intro e
  by_cases h : P.Crosses e.1 e.2
  · simp only [reference,ite_eq_left h]
    exact continuous_apply _
  simp only [reference,ite_eq_right h]
  exact continuous_const

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

theorem reference_curvature (c : Curvature B δ) : Curvature (P.reference B) δ := by
  refine ⟨c.nonneg,?_⟩
  intro x i j
  by_cases h : i = j
  · rw [h,dist_self]
    exact c.nonneg
  simp only [reference, P.transverse x i j h, P.transverse x j i (Ne.symm h)]
  by_cases a : P.Crosses x i
  · by_cases b : P.Crosses x j
    · simpa only [a,b,ite_true,(P.leave x i a).1,(P.leave x j b).1] using
        c.face (P.parentCell x) i j
    simp [a,b,(P.stay x j b).1,c.nonneg]
  by_cases b : P.Crosses x j
  · simp [a,b,(P.stay x i a).1,c.nonneg]
  simp [a,b,c.nonneg]

theorem decode_line (h : r < P.span v i) :
    P.parentCell (shiftAt (P.anchor v) i r) = v ∧
    P.within (shiftAt (P.anchor v) i r) i = r := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
  · have q := P.east.decode v.1 h
    rw [move_x]
    simp [parentCell,within,anchor,q,(P.north.at_base _).1,(P.time.at_base _).1]
  · have q := P.north.decode v.2.1 h
    rw [move_y]
    simp [parentCell,within,anchor,q,(P.east.at_base _).1,(P.time.at_base _).1]
  have q := P.time.decode v.2.2 h
  rw [move_t]
  simp [parentCell,within,anchor,q,(P.east.at_base _).1,(P.north.at_base _).1]

end Mesh

end KSVacuum.Haar.Forest.Rect
