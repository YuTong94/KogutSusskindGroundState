import KSVacuum.RectFillTreeFrame

/-!
# Gauge-invariant comparison between a child link and its blocked reference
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

theorem route_compare (c : Curvature U δ) :
    dist (P.route U x * U (x,i))
      (P.reference (P.block U) (x,i) * P.route U (x+step i)) ≤ 8*(k+1:ℝ)^2*δ := by
  have a := P.route_step x i c
  have n := c.nonneg
  by_cases h : P.Crosses x i
  · rw [reference,ite_eq_left h]
    refine (dist_triangle _ _ _).trans ((add_le_add a
      ((dist_triangle _ _ _).trans (add_le_add (d := 2*areaBound k δ) (P.route_cross x i c h) ?_))).trans ?_)
    · rw [shift_right,dist_comm]
      exact P.output_close c (P.parentCell x,i)
    unfold areaBound
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) n,
      mul_nonneg (sq_nonneg (k:ℝ)) n]
  rw [reference,ite_eq_right h,one_mul,route,route,(P.stay x i h).1,
    ← P.local_stay x i h]
  refine a.trans (mul_le_mul_of_nonneg_right ?_ n)
  nlinarith [sq_nonneg (k:ℝ)]

theorem remove_back (g h f : GroupQ) : dist (g * h⁻¹) f = dist g (f * h) := by
  rw [← shift_right _ _ h,inv_mul_cancel_right]

theorem frame_compare (c : Curvature U δ) (e : Edge N M T) :
    dist (changeFrame U (P.cellFrame U) e) (P.reference (P.block U) e) ≤
      8*(k+1:ℝ)^2*δ := by
  rcases e with ⟨x,i⟩
  simp only [changeFrame,cellFrame,inv_inv,tip,remove_back]
  exact P.route_compare x i c

end Mesh

end KSVacuum.Haar.Forest.Rect
