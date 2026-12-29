import KSVacuum.RegularActionFaces

/-!
# Trace estimate for nonlinear plaquette energy without a periodic test field
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Finset Real
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T : ℕ} (U : Edge N M T → GroupQ)
  (v y b : Energy.Lattice) (e : Index) (i a : Fin 3)
variable {r R : ℕ} {δ C : ℝ}
variable {k : ℕ} {g f : Uneven.AxisMap k} {c γ J K : ℝ} {D : Responses g f c}
open Uneven.Slab.Elliptic.PeriodicGrid.Forms
variable (x : Vert N M T) (j : Fin 3)
open Folding

theorem recover {g h : GroupQ} (w : dist g h < Chart.width / 4) :
    dist g h ^ 2 ≤ 9 * ∑ i, ‖angle (g*h⁻¹) i‖^2 := by
  let F := angle (g*h⁻¹)
  have r : rotate F = g*h⁻¹ := eq_mul_inv_of_mul_eq (angle_recovers w)
  have t : dist g h ≤ 3*‖F‖ := by
    rw [← end_dist,← r,dist_repr,map_one]
    exact rotate_gap F
  have q : ‖F‖ ≤ √(∑ i, ‖F i‖^2) := by
    apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
    intro i
    exact le_sqrt_of_sq_le (single_le_sum (f := fun j => ‖F j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
  have s := pow_le_pow_left₀ dist_nonneg
    (t.trans (mul_le_mul_of_nonneg_left q (by norm_num))) 2
  rw [mul_pow,sq_sqrt (by positivity)] at s
  exact s.trans_eq (by norm_num [F])

theorem square_trace (c : Curvature U δ) (p : δ < Chart.width / 4) :
    squares U x ≤ 18 * ∑ a,
      (‖faceAngle U 1 x 0 a‖^2 + ‖faceAngle U 2 x 0 a‖^2 + ‖faceAngle U 2 x 1 a‖^2) := by
  have r (i j : Fin 3) : face U x i j ^ 2 ≤ 9 * ∑ a, ‖faceAngle U i x j a‖^2 :=
    recover ((c.face x i j).trans_lt p)
  have t := square_sum U x
  rw [square_cost,square_cost,square_cost,face_flip U x 0 1,face_flip U x 0 2,
    face_flip U x 1 2] at t
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [t,r 1 0,r 2 0,r 2 1]

theorem trace_local (s : Assignment D γ J K) (c : Curvature U δ) (p : δ < Chart.width / 4) :
    squares U (project N M T v) ≤ 54*K *
      ∑ t ∈ hood v, ∑ a, D.value (v.1,t) (datum v U a) := by
  have b (a : Fin 3) :
      ‖faceAngle U 1 (project N M T v) 0 a‖^2 + ‖faceAngle U 2 (project N M T v) 0 a‖^2 +
        ‖faceAngle U 2 (project N M T v) 1 a‖^2 ≤
        3*K * ∑ t ∈ hood v, D.value (v.1,t) (datum v U a) := by
    have q := s.face _ (Series.datum_bounded v a U) v.1 v.2.1 v.2.2
    have r := q.1
    have k := q.2 0 (by decide)
    have l := q.2 1 (by decide)
    rw [horizontal_at,norm_neg,Complex.norm_real] at r
    rw [vertical_at U v 0 a (by decide),Complex.norm_real] at k
    rw [vertical_at U v 1 a (by decide),Complex.norm_real] at l
    linarith only [r,k,l]
  refine (square_trace U _ c p).trans ((mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (fun a _ => b a)) (by norm_num : (0:ℝ) ≤ 18)).trans_eq ?_)
  rw [← Finset.mul_sum,Finset.sum_comm]
  ring

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
