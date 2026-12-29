import KSVacuum.RectFillExchange

/-!
# The signed rectangle estimate with sharp plaquette count
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {U W : Edge N M T → GroupQ} {δ ε : ℝ}
  (x : Vert N M T) (i j : Fin 3) (a b d : ℤ)

theorem Exchange.strip {i j b} (h : Exchange U i 1 j b δ) :
    Exchange U i a j b (a.natAbs * δ) := by
  have pos : ∀ q : ℕ, Exchange U i q j b (q * δ) := by
    intro q
    induction q with
    | zero =>
      intro x
      simp
    | succ q ih =>
      rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul]
      exact ih.glue h
  cases a with
  | ofNat a => exact pos a
  | negSucc a => exact (pos (a+1)).reflect

theorem Curvature.rectangle (c : Curvature U δ) :
    Exchange U i a j b (a.natAbs * (b.natAbs * δ)) :=
  (((c.square j i).strip b).flip).strip a

theorem Curvature.filling (c : Curvature U δ) :
    dist (detour U x i a b d) (walk U x i d) ≤
      ((a.natAbs:ℝ)+b.natAbs) * (d.natAbs * δ) := by
  rw [detour, ← shift_right _ _ (connector U (shiftAt x i d) a b),
    inv_mul_cancel_right, connector, connector, offsetAt, add_mul, add_comm, mul_assoc]
  refine (dist_triangle _ (walk U x 0 a * (walk U (shiftAt x 0 a) i d *
    walk U (shiftAt (shiftAt x 0 a) i d) 1 b)) _).trans (add_le_add ?_ ?_)
  · rw [shift_left]
    exact c.rectangle 1 i b d _
  rw [← mul_assoc, ← mul_assoc, shift_swap _ 0 a d i, shift_right]
  exact c.rectangle 0 i a d _

end KSVacuum.Haar.Forest.Rect
