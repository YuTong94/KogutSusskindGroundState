import KSVacuum.RectFillMetric

/-!
# Composition and reflection of curvature estimates on adjacent rectangles
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {U W : Edge N M T → GroupQ} {δ ε : ℝ}
  (x : Vert N M T) (i j : Fin 3) (a b d : ℤ)

structure Curvature (U : Edge N M T → GroupQ) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  face : ∀ x i j, dist (U (x,i) * U (x+step i,j)) (U (x,j) * U (x+step j,i)) ≤ δ

def Exchange (U : Edge N M T → GroupQ) (i : Fin 3) (a : ℤ) (j : Fin 3) (b : ℤ) (δ : ℝ) :=
  ∀ x, dist (walk U x i a * walk U (shiftAt x i a) j b)
    (walk U x j b * walk U (shiftAt x j b) i a) ≤ δ

theorem Curvature.square (c : Curvature U δ) : Exchange U i 1 j 1 δ := by
  intro x
  simpa only [walk_one, shift_one] using c.face x i j

namespace Exchange

variable {i j a b d}

theorem flip (c : Exchange U i a j b δ) : Exchange U j b i a δ := fun x =>
  (dist_comm ..).trans_le (c x)

theorem reflect (c : Exchange U i a j b δ) : Exchange U i (-a) j b δ := by
  intro x
  have h := c (shiftAt x i (-a))
  rw [swap_dist, ← walk_back, shift_sum, neg_add_cancel, shift_zero, ← walk_back,
    shift_swap _ j b a, shift_sum, neg_add_cancel, shift_zero] at h
  exact h

theorem glue (h : Exchange U i a j b δ) (p : Exchange U i d j b ε) :
    Exchange U i (a+d) j b (δ+ε) := by
  intro x
  rw [← walk_join, ← walk_join _ _ i, ← shift_sum, mul_assoc, add_comm δ]
  refine (dist_triangle _ (walk U x i a * (walk U (shiftAt x i a) j b *
    walk U (shiftAt (shiftAt x i a) j b) i d)) _).trans (add_le_add ?_ ?_)
  · rw [shift_left]
    exact p _
  rw [← mul_assoc, ← mul_assoc, shift_swap _ i a b j, shift_right]
  exact h _

end Exchange

end KSVacuum.Haar.Forest.Rect
