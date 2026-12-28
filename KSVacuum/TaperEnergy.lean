import KSVacuum.ShiftVariation
import KSVacuum.TaperExpansion
import KSVacuum.LinkConversion

/-!
# Actual electric energy of tapered logarithm cells
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas

variable {d : ℝ} {f g : Color → ℂ}
open Initialization Initialization.Cells
variable {S : ℕ} (hS : 2 ≤ S)
open Physical.Tensor
set_option maxRecDepth 5000

variable {r C v : ℝ} {p : Cell S} {u z : SU2}

open Physical Haar Filter Topology
namespace LinkBox
variable (h : LinkBox d) (hd : reach S < d)
  (k : Estimates d r C) (hs : 3*reach S < r/2) (hv : 0 < v) (hv' : v ≤ 1)
  (a : EuclideanSpace ℂ (Cell S))

variable {N : ℕ} (hn : 0 < N) (e : Edge N)

theorem lift_sheet : ⇑(liftOne e (h.cellMap hS hd a)) =ᵐ[law N]
    (fun U => sheet d a (U e)) := by
  have b := (measurePreserving_eval (fun _ : Edge N => probability) e).quasiMeasurePreserving.ae_eq_comp
    (h.cell_ae hS hd a)
  filter_upwards [lift_value e (h.cellMap hS hd a),b] with U j l
  exact j.trans l

theorem lift_faded (v : ℝ) : ⇑(liftOne e (h.faded hS hd v a)) =ᵐ[law N]
    (fun U => tapered d v a (U e)) := by
  have b := (measurePreserving_eval (fun _ : Edge N => probability) e).quasiMeasurePreserving.ae_eq_comp
    (h.faded_ae hS hd a v)
  filter_upwards [lift_value e (h.faded hS hd v a),b] with U j l
  exact j.trans l

include k hs hv hv' in
theorem taper_variation :
    Physical.Variation hn (liftOne e (h.faded hS hd v a)) (2*C/v*‖a‖) := by
  intro i
  have hr := k.pos
  have hC := k.nonneg
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (half_pos hr)] with t ht
  rw [mem_ball_zero_iff,Real.norm_eq_abs] at ht
  let F := liftOne e (h.faded hS hd v a)
  let P := liftOne e (h.cellMap hS hd a)
  have eq : (C*|t|/v)*(‖orbit hn i P t‖+‖P‖) = 2*C/v*‖a‖*|t| := by
    rw [orbit,LinearIsometry.norm_map]
    unfold P
    rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
    ring
  rw [← eq]
  apply dominated_by_pair _ _ _ (by positivity)
  have q := (shift_preserves hn i t).quasiMeasurePreserving
  have w : ⇑P =ᵐ[law N] fun U => sheet d a (U e) := h.lift_sheet hS hd a e
  have z : ⇑F =ᵐ[law N] fun U => tapered d v a (U e) := h.lift_faded hS hd a e v
  filter_upwards [Lp.coeFn_sub (orbit hn i F t) F,orbit_ae hn i F t,orbit_ae hn i P t,
    w,z,q.ae_eq_comp w,q.ae_eq_comp z] with U x y b c a' j l
  change ‖(orbit hn i F t - F) U‖ ≤ _
  rw [x,Pi.sub_apply,y,b,a',c,j,l]
  have hU := shift_distance hn i t e U
  apply (sheet_change hS h k hs hv hv' a (u := Physical.shift hn i t U e) (z := U e)
    (hU.trans_lt ht)).trans
  dsimp only [Function.comp_apply]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hU hC) hv.le) (by positivity)

include k hs hv hv' in
theorem taper_state :
    ∃ w : States hn .full, w.val = liftOne e (h.faded hS hd v a) ∧
      casimir w ≤ (6*N^2:ℝ)*(2*C/v*‖a‖)^2 :=
  (h.taper_variation hS hd k hs hv hv' a hn e).state

end LinkBox
end KSVacuum.Atlas
