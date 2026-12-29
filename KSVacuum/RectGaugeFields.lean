import KSVacuum.RectGaugeAngles

/-!
# The inverse branch commutes with parent gauge changes near zero
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)

theorem moved_small (t : ‖y‖ < w.free/2) :
    y ∈ coords w.free P.Residual ∧ P.moved H y ∈ coords w.free P.Residual := by
  constructor
  · intro f _
    rw [Metric.mem_ball,dist_zero_right]
    exact (norm_le_pi_norm y f).trans_lt (t.trans (half_lt_self w.box.pos))
  intro f _
  rw [Metric.mem_ball,dist_zero_right]
  apply (turn_norm _ _).trans_lt
  linarith [norm_le_pi_norm y f]

theorem fields_reconstruct :
    P.fields w V y = P.reconstruct V (P.pivot V) (put (P.origin V) y) 1 w.star := rfl

theorem fields_frame (b : Curvature V w.parent) (t : ‖y‖ < w.free/2) :
    P.fields w (changeFrame V H) (P.moved H y) =
      changeFrame (P.fields w V y) (P.rootFrame H) := by
  have b' := (curvature_frame H).mpr b
  obtain ⟨d,d'⟩ := P.moved_small H w y t
  have n := P.reference_near V w.star w.box.pos.le d b w.enough
  have n' := P.reference_near (changeFrame V H) w.star w.box.pos.le d' b' w.enough
  let Y := P.solves V (P.pivot V) (put (P.origin V) y) w.star
  have u : ∀ s, ‖P.movedStar H Y s‖ ≤ w.star.radius := by
    intro s
    refine (P.moved_bound H s Y).trans ?_
    have c : ‖Y s‖ < w.star.radius / 2 := P.solved_bound s V _ _ _ n
    linarith
  have a : changeFrame (P.fields w V y) (P.rootFrame H) =
      P.assemble (P.pivot (changeFrame V H)) (P.movedStar H Y)
        (put (P.origin (changeFrame V H)) (P.moved H y)) 1 := by
    rw [P.pivot_frame,P.moved_put]
    exact P.assemble_frame H (P.pivot V) Y (put (P.origin V) y)
  rw [a,P.fields_reconstruct]
  refine P.recovers (changeFrame V H) (P.pivot (changeFrame V H)) (P.movedStar H Y)
    (put (P.origin (changeFrame V H)) (P.moved H y)) 1 w.star n' u ?_
  rw [← a,P.child_block_frame,P.fields_block V w b d]

end KSVacuum.Haar.Forest.Rect.Mesh
