import KSVacuum.RectWordGaps

/-!
# Only the first edge of a nonconstant black-anchor connector is reserved
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {G : Type} [Group G] (U W : Edge N M T → G)
  (x : Vert N M T) (i : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

def offsetAt := shiftAt (shiftAt x 0 a) 1 b

def connector := walk U x 0 a * walk U (shiftAt x 0 a) 1 b

def startPort (a b : ℤ) : Port :=
  if a = 0 then (1,polarity b) else (0,polarity a)

theorem between_small (p : a.natAbs < k) (h : Between a d) : d.natAbs < k := by
  unfold Between at h
  omega

namespace Mesh

theorem avoid_white (h : P.black v = false) (p : a.natAbs < k) :
    walk U (P.anchor v) i a = walk (P.clear U) (P.anchor v) i a := by
  apply P.walk_clear
  intro d q
  by_cases b : d = 0
  · rw [b,shift_zero]
    simp [onBlack,blackCell,cell_anchor,h]
  exact fun t => P.short_move d v i b (between_small a d p q) t.1

theorem start_black (w : a ≠ 0) (p : a.natAbs < k) :
    walk U (P.anchor s.val) i a = outgoingValue U (P.anchor s.val) (i,polarity a) *
      walk (P.clear U) (P.anchor s.val) i a := by
  apply P.walk_factor U _ _ _ (P.on_anchor s) w
  exact fun d h q c => P.short_move d _ i q (between_small a d p h) c.1

omit [NeZero M] [NeZero T] [NeZero m] [NeZero l] in
theorem second_clear (w : a ≠ 0) (p : a.natAbs < k) :
    walk U (shiftAt (P.anchor v) 0 a) 1 b =
      walk (P.clear U) (shiftAt (P.anchor v) 0 a) 1 b := by
  apply P.walk_clear
  intro d _
  rw [move_x,move_y]
  simp [onBlack,rooted,anchor,P.east.nearby v.1 a w p]

theorem end_clear (h : P.black v = false) (p : a.natAbs < k) (q : b.natAbs < k) :
    connector U (P.anchor v) a b = connector (P.clear U) (P.anchor v) a b := by
  rw [connector,connector,P.avoid_white U 0 a v h p]
  by_cases w : a = 0
  · rw [w,shift_zero,P.avoid_white U 1 b v h q]
  rw [P.second_clear U a b v w p]

theorem start_factor (w : a ≠ 0 ∨ b ≠ 0) (p : a.natAbs < k) (q : b.natAbs < k) :
    connector U (P.anchor s.val) a b = outgoingValue U (P.anchor s.val) (startPort a b) *
      connector (P.clear U) (P.anchor s.val) a b := by
  by_cases e : a = 0
  · subst a
    simp only [connector,walk_zero,shift_zero,one_mul,startPort,↓reduceIte]
    exact P.start_black U 1 b s (by omega) q
  rw [connector,connector,P.start_black U 0 a s e p,P.second_clear U a b _ e p,
    startPort,ite_eq_right e,mul_assoc]

end Mesh

end KSVacuum.Haar.Forest.Rect
