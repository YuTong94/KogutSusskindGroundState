import KSVacuum.RectWordLengths

/-!
# No other anchor lies in the interior of a straight output edge
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable [NeZero N] [NeZero n]

theorem Partition.interior (a : Partition k N n) (v : ZMod n) {t : ℤ}
    (p : 0 < t) (q : t < a.length v) :
    a.coord (a.base v + (t : ZMod N)) ≠ 0 := by
  have h := (a.decode v (r := t.toNat) (by omega)).2
  rw [← Int.cast_natCast (R := ZMod N),Int.toNat_of_nonneg p.le] at h
  omega

namespace Mesh
variable [NeZero M] [NeZero m] [NeZero l] [NeZero T]
variable (P : Mesh k N M T n m l) (v : Vert n m l) (i : Fin 3) {t : ℤ}

theorem interior (h : 0 < t) (q : t < P.span v i) : ¬P.rooted (shiftAt (P.anchor v) i t) := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [move_x]
    simp [rooted,anchor,P.east.interior v.1 h (show t < P.east.length v.1 from q)]
  · rw [move_y]
    simp [rooted,anchor,P.north.interior v.2.1 h (show t < P.north.length v.2.1 from q)]
  rw [move_t]
  simp [rooted,anchor,P.time.interior v.2.2 h (show t < P.time.length v.2.2 from q)]

theorem interior_signed (p : Port) (q : Between (P.travel v p) t) (w : t ≠ 0)
    (d : t ≠ P.travel v p) : ¬P.rooted (shiftAt (P.anchor v) p.1 t) := by
  rcases p with ⟨i,b⟩
  cases b
  · simp [travel,Between] at q d
    exact P.interior v i (by omega) (by omega)
  simp only [travel,Between,↓reduceIte] at q d
  have a := P.reaches (v-step i) i
  rw [sub_add_cancel] at a
  rw [← a,shift_sum]
  exact P.interior _ _ (by omega) (by omega)

theorem no_black (s : P.Star) (p : Port) (q : Between (P.travel s.val p) t) (w : t ≠ 0) :
    ¬P.onBlack (shiftAt (P.anchor s.val) p.1 t) := by
  by_cases d : t = P.travel s.val p
  · rw [d,destination]
    simp [onBlack,blackCell,cell_anchor,P.other_white s p]
  exact fun b => P.interior_signed _ _ q w d b.1

end Mesh

end KSVacuum.Haar.Forest.Rect
