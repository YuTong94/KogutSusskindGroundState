import KSVacuum.RectVariationStationary

/-!
# Uniform first-order link motion in the joint parent and free charts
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
open Jets Metric TreeChart TreeChart.Series Hessian.Coordinates
variable {δ ε ρ C : ℝ} {V : Edge n m l → GroupQ} (w : Window k)
  (b : Curvature V (w.parent/2)) (e : Edge N M T) {X Y : Edge n m l → Color}
  {u y : P.Scalar → ℝ}

theorem link_motion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → GroupQ} {a d : E} {S : Set E} (t : Convex ℝ S) (ha : a ∈ S) (hd : d ∈ S)
    (h : ∀ z ∈ S, AtLink 1 z f C) :
    dist (f a) (f d) ≤ C*‖a-d‖ := by
  rw [dist_repr]
  refine t.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun z => reprQ (f z))
    (fun z m => (h z m).smooth.differentiableAt (by norm_num)) ?_ hd ha
  intro z m
  have a := (h z m).bound 1 le_rfl
  rwa [norm_iteratedFDeriv_one,one_mul,pow_one] at a

def motion (w : Window k) := rate k 1 (jetConstant w 1)

theorem motion_nonneg (w : Window k) : 0 ≤ motion w := rate_nonneg _ _ _

include b

theorem joint_motion (h : ‖u‖ ≤ w.core) (t : ‖y‖ ≤ w.core)
    (g : ‖X‖ ≤ w.parentRadius) (a : ‖Y‖ ≤ w.parentRadius) :
    dist (P.fields w (shiftedParent V X) (P.bundle u) e)
      (P.fields w (shiftedParent V Y) (P.bundle y) e) ≤
        motion w * max ‖X-Y‖ ‖u-y‖ := by
  have d := (convex_closedBall (0 : Edge n m l → Color) w.parentRadius).prod
    (convex_closedBall (0 : P.Scalar → ℝ) w.core)
  have hx : (X,u) ∈ closedBall 0 w.parentRadius ×ˢ closedBall 0 w.core :=
    ⟨by rw [mem_closedBall,dist_zero_right]; exact g,by rw [mem_closedBall,dist_zero_right]; exact h⟩
  have hy : (Y,y) ∈ closedBall 0 w.parentRadius ×ˢ closedBall 0 w.core :=
    ⟨by rw [mem_closedBall,dist_zero_right]; exact a,by rw [mem_closedBall,dist_zero_right]; exact t⟩
  have z := link_motion (C := motion w) (f := fun z : P.Joint => P.fields w (shiftedParent V z.1) (P.bundle z.2) e)
    d hx hy (fun z hz => P.joint_fields w (X := z.1) (u := z.2) (jetBound w 1) b
      (by simpa only [mem_closedBall,dist_zero_right] using hz.2)
      (by simpa only [mem_closedBall,dist_zero_right] using hz.1) e)
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub] using z

theorem free_motion (h : ‖u‖ ≤ w.core) :
    dist (P.fields w V (P.bundle u) e) (P.fields w V 0 e) ≤ motion w * ‖u‖ := by
  have l : ‖(0 : Edge n m l → Color)‖ ≤ w.parentRadius := by
    rw [norm_zero]; exact w.radius_pos.le
  have c : ‖(0 : P.Scalar → ℝ)‖ ≤ w.core := by rw [norm_zero]; exact w.core_pos.le
  simpa only [shifted_zero,sub_zero,norm_zero,map_zero,max_eq_right (norm_nonneg _)] using
    P.joint_motion w b e h c l l

end KSVacuum.Haar.Forest.Rect.Mesh
