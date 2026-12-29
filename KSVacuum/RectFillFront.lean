import KSVacuum.RectFillOrdered

/-!
# Moving a chosen leg to the front of an ordered path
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

theorem Curvature.front (c : Curvature U δ) :
    dist (ordered x z U) (walk U x i (z i) *
      ordered (shiftAt x i (z i)) (clearAt i z) U) ≤
      ((z 0).natAbs + ((z 1).natAbs:ℝ)) * ((z i).natAbs * δ) := by
  have h := c.nonneg
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · simp [ordered,clearAt,connector,offsetAt,mul_assoc]
    positivity
  · simp [ordered,clearAt,connector,offsetAt,← mul_assoc,shift_swap _ 0 _ _ 1]
    refine (c.rectangle 0 1 (z 0) (z 1) x).trans ?_
    simp only [← mul_assoc]
    simp
    gcongr
    exact le_add_of_nonneg_right (abs_nonneg _)
  simpa [ordered,clearAt,offsetAt] using c.through x 2 (z 0) (z 1) (z 2)

theorem Curvature.move_pair (c : Curvature U δ) (r : Fin 3) :
    dist (walk U x i a * walk U (shiftAt x i a) j b *
        walk U (shiftAt (shiftAt x i a) j b) r d)
      (walk U x r d * (walk U (shiftAt x r d) i a *
        walk U (shiftAt (shiftAt x r d) i a) j b)) ≤
      ((a.natAbs:ℝ) + b.natAbs) * (d.natAbs * δ) := by
  rw [add_mul, add_comm _ ((b.natAbs:ℝ)*_), mul_assoc]
  refine (dist_triangle _ (walk U x i a * (walk U (shiftAt x i a) r d *
    walk U (shiftAt (shiftAt x i a) r d) j b)) _).trans (add_le_add ?_ ?_)
  · rw [shift_left]
    exact c.rectangle j r b d _
  rw [← mul_assoc,← mul_assoc,shift_swap _ i a d r,shift_right]
  exact c.rectangle i r a d _

end KSVacuum.Haar.Forest.Rect
