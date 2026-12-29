import KSVacuum.RectForceLinks

/-!
# Reference curvature of the reconstructed child at zero free field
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
variable (hV : Curvature V δ) (lδ : δ ≤ w.parent/2)
  (size : FitsWindow n m l 11) (q : 2*(11:ℕ)*δ ≤ w.chartSize)

theorem zero_field (lε : 0 ≤ ε) (a : ε ≤ w.chartSize) (h : ∀ f, dist (V f) 1 ≤ ε) :
    dist (P.fields w V 0 e) 1 ≤ motion w * (Rect.logCost*ε) := by
  have h₁ : ∀ f, dist (V f) ((1 : Edge n m l → GroupQ) f) ≤ ε := h
  have g := increment_norm lε h₁
  obtain ⟨r,s⟩ := w.local_chart a lε
  have b := (trivial n m l).mono (half_pos w.parent_pos).le
  have c : ‖(0 : P.Scalar → ℝ)‖ ≤ w.core := by rw [norm_zero]; exact w.core_pos.le
  have z := P.joint_motion w b e c c (g.trans s)
    (Y := 0) (by rw [norm_zero]; exact w.radius_pos.le)
  rw [parent_recovers h₁ r,shifted_zero,map_zero,P.fields_one,sub_zero,sub_zero,norm_zero,
    max_eq_left (norm_nonneg _)] at z
  exact z.trans (mul_le_mul_of_nonneg_left g (motion_nonneg w))

def childCost (w : Window k) := motion w * (Rect.logCost * 22)

theorem childCost_nonneg (w : Window k) : 0 ≤ childCost w :=
  mul_nonneg (motion_nonneg w) (mul_nonneg logCost_pos.le (by norm_num))

include hV lδ size q

theorem zero_window (r : Near 1 x e.1) :
    dist (changeFrame (P.fields w V 0) (P.rootFrame (align V (P.parentCell x))) e) 1 ≤
      childCost w * δ := by
  let v := P.parentCell x
  have a := (P.fields_frame (align V v) V w 0 (hV.mono (lδ.trans (half_le_self w.parent_pos.le)))
    (by rw [norm_zero]; exact half_pos w.box.pos))
  have m : P.moved (align V v) 0 = 0 := funext fun _ => map_zero _
  rw [m] at a
  have t : 1/k + 10 ≤ 11 := by have := Nat.div_le_self 1 k; omega
  have b := P.fields_around (x := x) (r := 1) (y := 0) (y' := 0) w
    ((clipped_agree V v 11).mono t) (fun _ _ => rfl)
  rw [← a,b e r]
  refine (P.zero_field w e (by have := hV.nonneg; positivity) q (clipped_small V v hV size)).trans_eq ?_
  unfold childCost
  norm_num
  ring

theorem zero_curvature : Curvature (P.fields w V 0) (4 * childCost w * δ) := by
  have t := childCost_nonneg w
  have s := hV.nonneg
  refine ⟨by positivity,fun x i j => ?_⟩
  let H := P.rootFrame (align V (P.parentCell x))
  let W := changeFrame (P.fields w V 0) H
  have e (i j : Fin 3) : dist (W (x,i)*W (x+step i,j)) 1 ≤ 2*(childCost w*δ) := by
    have a := join_dist (W (x,i)) 1 (W (x+step i,j)) 1
    rw [one_mul] at a
    rw [two_mul]
    exact a.trans (add_le_add (P.zero_window x w _ hV lδ size q (.refl _))
      (P.zero_window x w _ hV lδ size q (near_add _)))
  rw [← face_frame x i j H]
  refine (dist_triangle _ 1 _).trans ((add_le_add (e i j) ((dist_comm _ _).le.trans (e j i))).trans ?_)
  exact le_of_eq (by ring)

end KSVacuum.Haar.Forest.Rect.Mesh
