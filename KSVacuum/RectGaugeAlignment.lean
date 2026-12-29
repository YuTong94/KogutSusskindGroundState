import KSVacuum.RectGaugeLift

/-!
# A local tree frame and a globally small parent agreeing on the window
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Finset TreeChart
variable {N M T R : ℕ} [NeZero N] [NeZero M] [NeZero T]
  (U : Edge N M T → GroupQ) (x y : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
variable {δ ε : ℝ}

def align (U : Edge N M T → GroupQ) (x y : Vert N M T) :=
  (ordered x (relative x y) U)⁻¹

theorem aligned (p : FitsWindow N M T R) (h : Near R x y) :
    changeFrame U (align U x) (y,i) = loop U x (relative x y) i := by
  rw [changeFrame,align,inv_inv,tip,align,relative_step x y i p h,loop,arrives]

theorem aligned_small (b : Curvature U δ) (p : FitsWindow N M T R)
    (e : Edge N M T) (h : Near R x e.1) :
    dist (changeFrame U (align U x) e) 1 ≤ 2*R*δ := by
  rcases e with ⟨y,i⟩
  rw [aligned U x y i p h]
  exact small_loop U x _ i (relative_short x y h) (fun _ _ => b.face _) b.nonneg

def clipped (U : Edge N M T → GroupQ) (x : Vert N M T) (R : ℕ) (e : Edge N M T) :=
  if Near R x e.1 then changeFrame U (align U x) e else 1

omit [NeZero N] [NeZero M] [NeZero T] in
theorem clipped_agree (R : ℕ) : Agree x R (changeFrame U (align U x)) (clipped U x R) := by
  intro e h
  rw [clipped,ite_eq_left h]

theorem clipped_small (b : Curvature U δ) (p : FitsWindow N M T R) (e : Edge N M T) :
    dist (clipped U x R e) 1 ≤ 2*R*δ := by
  have t := b.nonneg
  rw [clipped]
  split
  · exact aligned_small U x b p e (by assumption)
  rw [dist_self]
  positivity

omit [NeZero N] [NeZero M] [NeZero T] in
theorem link_curvature (q : 0 ≤ ε) (h : ∀ e, dist (U e) 1 ≤ ε) :
    Curvature U (4*ε) := by
  have t (e f) : dist (U e * U f) 1 ≤ ε + ε := by
    apply le_trans (dist_triangle _ (U e) _)
    exact add_le_add (by simpa only [mul_one] using (shift_left (U f) 1 (U e)).le.trans (h f)) (h e)
  refine ⟨by positivity,fun v i j => ?_⟩
  rw [show 4*ε = (ε+ε)+(ε+ε) by ring]
  exact (dist_triangle _ 1 _).trans (add_le_add (t _ _) ((dist_comm _ _).le.trans (t _ _)))

theorem clipped_curvature (b : Curvature U δ) (p : FitsWindow N M T R) :
    Curvature (clipped U x R) (4*(2*R*δ)) :=
  link_curvature _ (by have := b.nonneg; positivity) (clipped_small U x b p)

end KSVacuum.Haar.Forest.Rect.Mesh
