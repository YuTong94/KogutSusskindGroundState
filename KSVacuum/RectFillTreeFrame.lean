import KSVacuum.RectFillLocal

/-!
# The cell frame and its crossing error before normalization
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
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

def route (U : Edge N M T → GroupQ) (x : Vert N M T) :=
  ordered (P.anchor (P.parentCell x)) (P.localAt x) U

def cellFrame (U : Edge N M T → GroupQ) (x : Vert N M T) := (P.route U x)⁻¹

theorem cellFrame_anchor : P.cellFrame U (P.anchor v) = 1 := by
  rw [cellFrame,route,local_anchor,ordered_zero,inv_one]

theorem route_step (c : Curvature U δ) :
    dist (P.route U x * U (x,i))
      (ordered (P.anchor (P.parentCell x)) (advanceAt i (P.localAt x) 1) U) ≤ 2*k*δ := by
  have q := c.final_step (P.anchor (P.parentCell x)) i (P.localAt x)
  rw [P.local_arrive,P.local_abs,P.local_abs] at q
  refine q.trans (mul_le_mul_of_nonneg_right ?_ c.nonneg)
  exact_mod_cast (show P.within x 1 + P.within x 2 ≤ 2*k by
    have := P.within_max x 1
    have := P.within_max x 2
    omega)

theorem route_cross (c : Curvature U δ) (h : P.Crosses x i) :
    dist (ordered (P.anchor (P.parentCell x)) (advanceAt i (P.localAt x) 1) U)
      (P.coarse U (P.parentCell x,i) * P.route U (x+step i)) ≤ 2*(k+1:ℝ)^2*δ := by
  have a := c.front (P.anchor (P.parentCell x)) i (advanceAt i (P.localAt x) 1)
  rw [P.local_reset x i h, P.local_length x i h, P.reaches, ← (P.leave x i h).1,
    Int.natAbs_natCast] at a
  refine a.trans ?_
  have q := c.nonneg
  have u (j) : ((advanceAt i (P.localAt x) 1 j).natAbs:ℝ) ≤ k+1 := by
    exact_mod_cast P.local_bound x i j
  have b : (P.span (P.parentCell x) i:ℝ) ≤ k+1 := by
    exact_mod_cast (P.span_bounds (P.parentCell x) i).2
  rw [sq,← mul_assoc (2:ℝ),two_mul (k+1:ℝ),mul_assoc _ _ δ]
  gcongr <;> exact u _

end Mesh

end KSVacuum.Haar.Forest.Rect
