import KSVacuum.RectFillVariation

/-!
# Coordinate-ordered paths and signed displacement on the periodic extension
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

def arrive := shiftAt (offsetAt x (z 0) (z 1)) 2 (z 2)

def ordered (U : Edge N M T → GroupQ) :=
  connector U x (z 0) (z 1) * walk U (offsetAt x (z 0) (z 1)) 2 (z 2)

def advanceAt := Function.update z i (z i + e)

def clearAt := Function.update z i 0

theorem arrive_zero : arrive x 0 = x := by simp [arrive,offsetAt]

theorem ordered_zero : ordered x 0 U = 1 := by simp [ordered,connector]

theorem arrive_shift : arrive (shiftAt x i d) z = shiftAt (arrive x z) i d := by
  rw [arrive,arrive,offset_shift,shift_swap _ i d _ 2]

theorem arrive_advance : arrive x (advanceAt i z e) = shiftAt (arrive x z) i e := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · simp [arrive,offsetAt,advanceAt,show (1:Fin 3) ≠ 0 by decide,
      show (2:Fin 3) ≠ 0 by decide,← shift_sum,shift_swap _ 0 e _ 1,shift_swap _ 0 e _ 2]
  · simp [arrive,offsetAt,advanceAt,show (2:Fin 3) ≠ 1 by decide,
      ← shift_sum,shift_swap _ 1 e _ 2]
  simp [arrive,offsetAt,advanceAt,← shift_sum]

theorem Curvature.through (c : Curvature U δ) :
    dist (connector U x a b * walk U (offsetAt x a b) i d)
      (walk U x i d * connector U (shiftAt x i d) a b) ≤
      ((a.natAbs:ℝ) + b.natAbs) * (d.natAbs * δ) := by
  have h := c.filling x i a b d
  rw [detour,← shift_right _ _ (connector U (shiftAt x i d) a b),
    inv_mul_cancel_right] at h
  exact h

end KSVacuum.Haar.Forest.Rect
