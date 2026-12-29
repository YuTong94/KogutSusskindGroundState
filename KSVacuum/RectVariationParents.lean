import KSVacuum.RectGaugeAlignment
import KSVacuum.HessianChartSection

/-!
# Uniform parent coordinates inside the admitted curvature threshold
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian Hessian.Coordinates Jets Metric Finset
variable {k n m l r N M T : ℕ}
  {V W : Edge n m l → GroupQ} {X Y : Edge n m l → Color}
  (w : Window k) {ε δ : ℝ}

theorem nearby_curvature (h : Curvature V δ) (l : 0 ≤ ε)
    (e : ∀ i, dist (W i) (V i) ≤ ε) : Curvature W (δ+4*ε) := by
  have u := h.nonneg
  have q (i j) : dist (W i * W j) (V i * V j) ≤ 2*ε :=
    (join_dist _ _ _ _).trans ((add_le_add (e i) (e j)).trans_eq (two_mul _).symm)
  refine ⟨by positivity,fun v i j => ?_⟩
  have a := h.face v i j
  apply (dist_triangle _ (V (v,i)*V (v+step i,j)) _).trans
  apply (add_le_add (q _ _) ((dist_triangle _ (V (v,j)*V (v+step j,i)) _).trans
    (add_le_add a ((dist_comm _ _).le.trans (q _ _))))).trans
  linarith

def Window.parentRadius (w : Window k) := min 1 (w.parent/24)

theorem Window.radius_pos (w : Window k) : 0 < w.parentRadius :=
  lt_min one_pos (div_pos w.parent_pos (by norm_num))

def shiftedParent (V : Edge n m l → GroupQ) (X : Edge n m l → Color) (i : Edge n m l) :=
  rotate (X i) * V i

@[simp] theorem shifted_zero : shiftedParent V 0 = V := by
  funext i
  simp [shiftedParent]

variable [NeZero n] [NeZero m] [NeZero l]

theorem shifted_dist (i : Edge n m l) : dist (shiftedParent V X i) (V i) ≤ 3*‖X‖ := by
  have t := shift_right (rotate (X i)) 1 (V i)
  rw [one_mul] at t
  rw [shiftedParent,t,dist_repr,map_one]
  exact (rotate_gap _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by norm_num))

theorem shifted_ok (b : Curvature V (w.parent/2)) (h : ‖X‖ ≤ w.parentRadius) :
    Curvature (shiftedParent V X) w.parent := by
  refine (nearby_curvature b (show 0 ≤ 3*‖X‖ by positivity) (shifted_dist (X := X))).mono ?_
  linarith [h.trans (min_le_right _ _)]

def increment (V W : Edge n m l → GroupQ) := fun i => angle (W i * (V i)⁻¹)

theorem increment_norm (l : 0 ≤ ε) (e : ∀ i, dist (W i) (V i) ≤ ε) :
    ‖increment V W‖ ≤ Rect.logCost * ε :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg logCost_pos.le l)).mpr fun i =>
    (angle_bound _ _).trans (mul_le_mul_of_nonneg_left (e i) logCost_pos.le)

omit [NeZero n] [NeZero m] [NeZero l] in
theorem parent_recovers (e : ∀ i, dist (W i) (V i) ≤ ε) (s : ε < Chart.width/4) :
    shiftedParent V (increment V W) = W := by
  funext i
  exact angle_recovers ((e i).trans_lt s)

end KSVacuum.Haar.Forest.Rect.Mesh
