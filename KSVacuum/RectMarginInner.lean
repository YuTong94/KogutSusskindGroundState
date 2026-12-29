import KSVacuum.RectMarginOuter

/-!
# The regular fiber contains a ball about every sufficiently interior reconstruction
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Metric StarBlock Atlas.ArrayChart
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (w : Window k) {u y : P.Scalar → ℝ} {δ ε : ℝ}
open Real

def ballSlope (w : Window k) := min (1/2) (allowance (1/(2*π)) (4*motion w))

theorem ballSlope_pos (w : Window k) : 0 < ballSlope w :=
  lt_min (by norm_num) (allowance_pos (by positivity) _)

theorem ballSlope_error (w : Window k) (p : 0 ≤ δ) :
    4 * (motion w * (ballSlope w * δ)) ≤ δ/(2*π) := by
  have h := allowance_bound (ballSlope_pos w).le (show ballSlope w ≤ allowance (1/(2*π)) (4 * motion w)
    from min_le_right ..)
  simpa only [← mul_assoc,one_div,inv_mul_eq_div] using mul_le_mul_of_nonneg_right h p

theorem tube_inner (b : Curvature V (w.parent/2))
    (p : 0 ≤ δ) (s : δ ≤ 2*π) (a : δ ≤ w.core) (h : ‖u‖ ≤ w.core/2)
    (inside : Curvature (P.fields w V (P.bundle u)) (δ/(2*π))) :
    closedBall u (ballSlope w * δ) ⊆ P.tube w V δ := by
  intro y hy
  rw [mem_closedBall,dist_eq_norm] at hy
  have hu := h.trans (half_le_self w.core_pos.le)
  have q : ‖y‖ ≤ w.core := by
    apply (norm_le_norm_sub_add y u).trans
    have z := mul_le_mul_of_nonneg_right (show ballSlope w ≤ 1/2 from min_le_left ..) p
    linarith only [hy,z,a,h]
  have e := mul_nonneg (motion_nonneg w) (mul_nonneg (ballSlope_pos w).le p)
  refine ⟨P.in_cube w q, (nearby_curvature inside e
    (fun i => (P.fields_motion w b q hu i).trans
      (mul_le_mul_of_nonneg_left hy (motion_nonneg _)))).mono ?_⟩
  refine (add_le_add le_rfl (ballSlope_error w p)).trans ?_
  rw [show δ/(2*π) + δ/(2*π) = δ/π by ring]
  exact (chord_bounds p s).1

end KSVacuum.Haar.Forest.Rect.Mesh
