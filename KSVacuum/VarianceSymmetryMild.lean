import KSVacuum.VarianceSymmetryAligned
import KSVacuum.RectLiftAngles

/-!
# An aligned tree box satisfies the stationary chart inequalities and the local curvature bound
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow hiding tip
variable {n m l L : ℕ} (v : Energy.Lattice)
variable [NeZero n] [NeZero m] [NeZero l] (V : Edge n m l → GroupQ)
  {δ : ℝ} (b : Curvature V δ) (p : FitsWindow n m l L)
include b p

theorem boxAngles_mild :
    Mild (project n m l v) δ (boxAngles n m l v L V) := by
  rw [windowLinks_angles v V p]
  intro e R h
  by_cases a : inWindow (project n m l v) L e
  · have u := clipped_mild (project n m l v) V b p e R h
    rw [increment,clipped,ite_eq_left a.1] at u
    rw [increment,windowLinks,ite_eq_left a]
    exact u
  rw [increment,windowLinks,ite_eq_right a,Pi.one_apply,inv_one,mul_one,angle_one,norm_zero]
  exact mul_nonneg logCost_pos.le (by have := b.nonneg; positivity)

variable {k : ℕ} (w : Window k) {α A γ J B : ℝ}
  (inside : 2*L*δ ≤ cutRadius w α A γ J B)
include inside

theorem boxAngles_chart :
    let x := project n m l v
    let W := windowLinks V x L
    let X := boxAngles n m l v L V
    Curvature W (curvatureLimit w α A γ J B/2) ∧ shiftedParent 1 X = W ∧
      ‖X‖ ≤ Rect.logCost * (2*L*δ) ∧ ‖X‖ ≤ chartRadius w α A γ J B ∧ Mild x δ X := by
  have q : 2*L*δ ≤ curvatureLimit w α A γ J B/8 := inside.trans (min_le_left ..)
  have r := inside.trans (min_le_right ..)
  have u := boxAngles_norm v V p b
  have t : 0 ≤ 2*L*δ := by have := b.nonneg; positivity
  refine ⟨(windowLinks_curvature V _ p b).mono ?_,boxAngles_recovers v V p b ?_,u,
    u.trans (allowance_bound t (r.trans (min_le_right ..))),boxAngles_mild v V b p⟩
  · linarith only [q]
  linarith only [Chart.width_pos,r.trans (min_le_left ..)]

end KSVacuum.Haar.Forest.Rect.Mesh
