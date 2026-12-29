import KSVacuum.RectFoldTent

/-!
# Folding an axis into a bounded neighborhood, leaving short periods unchanged
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Folding

variable {k n m l r t R N M T : ℕ} {x y : ZMod N} {a : ℤ}

def axis (r : ℕ) (x y : ZMod N) : ZMod N :=
  if 4*r < N then x + (fold N r (y-x).val : ZMod N) else y

def slope (r : ℕ) (x y : ZMod N) : ℤ :=
  if 4*r < N then fold N r (y+1-x).val - fold N r (y-x).val else 1

theorem axis_step : axis r x (y+1) = axis r x y + (slope r x y : ZMod N) := by
  unfold axis slope
  split <;> simp [add_assoc]

variable [NeZero N]

theorem next_val (y : ZMod N) :
    ((y+1).val:ℤ) = if y.val + 1 = N then 0 else (y.val:ℤ)+1 := by
  have a := ZMod.val_lt y
  have b := ZMod.val_intCast (n := N) ((y.val:ℤ)+1)
  rw [Int.cast_add,Int.cast_one,Int.cast_natCast,ZMod.natCast_zmod_val] at b
  rw [b]
  split
  next h =>
    rw [show (y.val:ℤ)+1 = N by omega,Int.emod_self]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]

theorem slope_small (x y : ZMod N) (r : ℕ) : (slope r x y).natAbs ≤ 1 := by
  rw [slope,add_sub_right_comm y 1 x,next_val]
  split
  next h =>
    split
    next w =>
      rw [fold_origin _ _ h,← fold_wind _ _ h,← show ((y-x).val:ℤ)+1 = N by omega]
      exact fold_step h _
    exact fold_step h _
  decide

theorem axis_range (x y : ZMod N) (r : ℕ) : Around (4*r) x (axis r x y) := by
  unfold axis
  split
  · exact ⟨fold N r (y-x).val,(fold_bound ..).trans (by omega),rfl⟩
  have b := ZMod.val_lt (y-x)
  exact ⟨(y-x).val,by omega,by simp⟩

theorem axis_local (h : Around r x y) : axis r x y = y := by
  obtain ⟨a,q,rfl⟩ := h
  unfold axis
  split
  next e => rw [add_sub_cancel_left,fold_local e q]
  rfl

theorem slope_local (h : Around r x y) : slope (r+1) x y = 1 := by
  obtain ⟨a,q,rfl⟩ := h
  unfold slope
  split
  next u =>
    rw [add_assoc,add_sub_cancel_left,add_sub_cancel_left,← Int.cast_one (R := ZMod N),
      ← Int.cast_add,fold_local u (by omega),fold_local u (by omega)]
    omega
  rfl

end KSVacuum.Haar.Forest.Rect.Folding
