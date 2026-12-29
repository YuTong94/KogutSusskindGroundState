import KSVacuum.RegularActionRemainder
import KSVacuum.RectTensorDistance

/-!
# Fourth-power radius control of the frame discrepancy by local curvature squared
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Finset Real
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T : ℕ} (U : Edge N M T → GroupQ)
  (v y b : Energy.Lattice) (e : Index) (i a : Fin 3)
variable {r R : ℕ} {δ C : ℝ}
variable {k : ℕ} {g f : Uneven.AxisMap k} {c γ J K : ℝ} {D : Responses g f c}

def extent := 7 + Series.distance y e

theorem extent_le : (extent y e : ℝ) ≤ rootDist y e + 8 := by
  rw [extent,Nat.cast_add,Nat.cast_ofNat]
  linarith only [Series.distance_le y e]

theorem four_terms {x : ℝ} (p : 1 ≤ x) (u : 0 ≤ δ) :
    2*x*δ ≤ 6*x^2*δ :=
  mul_le_mul_of_nonneg_right (by nlinarith only [p,sq_nonneg (x-1)]) u

theorem discrepancy_at (p : InBox (displace v y) 7) (u : 0 ≤ δ)
    (h : Folding.LocalBound U (project N M T v) (extent y e) δ) :
    ‖discrepancy U v y a e‖ ≤ 72*errorCost * (extent y e:ℝ)^4 * δ^2 := by
  let R := (extent y e:ℝ)
  have l : 1 ≤ R := by unfold R extent; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Series.distance y e)]
  have t := Series.in_radius y e
  have w (z : Energy.Lattice) (q : InBox (displace y z) (Series.distance y e)) :
      dist (transport U v y z) 1 ≤ 6*R^2*δ := by
    refine (change_small U v y z p u h q).trans ?_
    have m : (Series.distance y e:ℝ) ≤ R := Nat.cast_le.mpr (Nat.le_add_left _ _)
    change 3*(Series.distance y e:ℝ)*(2*R*δ) ≤ _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 3))
      (mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans l)) u)).trans_eq (by ring)
  have s : InBox (displace y (Energy.Flow.tip e)) (Series.distance y e) :=
    (at_tip y e) ▸ t.2
  have b := same_product (w _ t.1)
    ((link_small U v y e p u h t.1).trans (four_terms l u))
    ((link_rotated U v y e p u h t.1).trans (four_terms l u))
    (w _ s) (transport_step U v y e)
  have j := (norm_le_pi_norm _ a).trans b
  simp only [discrepancy,aligned,Energy.Flow.gradient,gauge,datum,chi,Pi.sub_apply,← Complex.ofReal_sub,
    Complex.norm_real]
  exact j.trans_eq (by ring)

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
