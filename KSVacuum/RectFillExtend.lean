import KSVacuum.RectFillFront

/-!
# Cost of reordering one appended signed displacement
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {U W : Edge N M T → GroupQ} {δ ε : ℝ}
  (x : Vert N M T) (i j : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)
variable (z : Fin 3 → ℤ) (e : ℤ)

theorem Curvature.extend (c : Curvature U δ) :
    dist (ordered x z U * walk U (arrive x z) i e) (ordered x (advanceAt i z e) U) ≤
      (((z 1).natAbs:ℝ) + (z 2).natAbs) * (e.natAbs * δ) := by
  have h := c.nonneg
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · have q := c.move_pair (shiftAt x 0 (z 0)) 1 2 (z 1) (z 2) e 0
    simpa [ordered,arrive,advanceAt,connector,offsetAt,← walk_join,← shift_sum,
      mul_assoc] using q
  · have q := c.rectangle 2 1 (z 2) e (offsetAt x (z 0) (z 1))
    have p := q.trans (show ((z 2).natAbs:ℝ) * (e.natAbs * δ) ≤
        (((z 1).natAbs:ℝ) + (z 2).natAbs) * (e.natAbs * δ) from
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
    simpa [ordered,arrive,advanceAt,connector,offsetAt,← walk_join,← shift_sum,
      mul_assoc] using p
  simp [ordered,arrive,advanceAt,← walk_join,mul_assoc]
  positivity

theorem Curvature.final_step (c : Curvature U δ) :
    dist (ordered x z U * U (arrive x z,i)) (ordered x (advanceAt i z 1) U) ≤
      (((z 1).natAbs:ℝ) + (z 2).natAbs) * δ := by
  simpa only [walk_one, Int.natAbs_one, Nat.cast_one, one_mul] using c.extend x i z 1

end KSVacuum.Haar.Forest.Rect
