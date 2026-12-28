import KSVacuum.TaperDifference

/-!
# Pointwise expansion of the tapered Haar state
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

def sheet (d : ℝ) (a : EuclideanSpace ℂ (Cell S)) (u : SU2) :=
  ∑ p, a p • wrap d (pixel p) u

def tapered (d v : ℝ) (a : EuclideanSpace ℂ (Cell S)) (u : SU2) :=
  ∑ p, a p • fadedValue d v p u

theorem fade_sub (d v : ℝ) (p : Cell S) (u : SU2) :
    fadedValue d v p u = wrap d (pixel p) u - wrap d (removed v p) u := by
  by_cases h : u ∈ patch d
  · simp only [fadedValue,wrap,Set.indicator_of_mem h,halfDensity,removed]
    rw [smul_comm _ (1 - _),sub_smul,one_smul,sub_sub_cancel]
  simp [fadedValue,wrap,h]

namespace LinkBox
variable (h : LinkBox d) (hd : reach S < d) (a : EuclideanSpace ℂ (Cell S))

theorem cell_ae : ⇑(h.cellMap hS hd a) =ᵐ[linkHaar] sheet d a := by
  have k (p : Cell S) : ⇑(a p • h.state p) =ᵐ[linkHaar] fun u => a p • wrap d (pixel p) u := by
    filter_upwards [Lp.coeFn_smul (a p) (h.state p),h.state_ae p] with u e t
    rw [e,Pi.smul_apply,t]
  change ⇑(∑ p, a p • h.state p) =ᵐ[linkHaar] _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun p => a p • h.state p),
    ae_all_iff.mpr k] with u e t
  rw [e,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => t i

theorem faded_ae (v : ℝ) : ⇑(h.faded hS hd v a) =ᵐ[linkHaar] tapered d v a := by
  have k (p : Cell S) : ⇑(a p • h.lossWave v p) =ᵐ[linkHaar]
      fun u => a p • wrap d (removed v p) u := by
    filter_upwards [Lp.coeFn_smul (a p) (h.lossWave v p),h.loss_ae v p] with u e t
    rw [e,Pi.smul_apply,t]
  unfold faded
  filter_upwards [Lp.coeFn_sub (h.cellMap hS hd a) (∑ i, a i • h.lossWave v i),
    h.cell_ae hS hd a,Lp.coeFn_finsetSum Finset.univ (fun p => a p • h.lossWave v p),
    ae_all_iff.mpr k] with u e t z b
  rw [e,Pi.sub_apply,t,z,Finset.sum_apply,sheet,tapered,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [b,fade_sub,smul_sub]

end LinkBox

include hS in
theorem sheet_norm (d : ℝ) (a : EuclideanSpace ℂ (Cell S)) (u : SU2) :
    ‖sheet d a u‖ = ∑ p, ‖a p‖ * ‖wrap d (pixel p) u‖ := by
  classical
  by_cases e : ∃ p : Cell S, angle u ∈ cell p
  · obtain ⟨p,hp⟩ := e
    have k (q : Cell S) (hne : q ≠ p) : wrap d (pixel q) u = 0 :=
      pixel_zero (fun hq => hne (cell_unique hS hq hp))
    rw [sheet,Finset.sum_eq_single_of_mem p (Finset.mem_univ _)
      (fun i _ hi => by rw [k i hi,smul_zero]),norm_smul,
      Finset.sum_eq_single_of_mem p (Finset.mem_univ _) (fun i _ hi => by
        rw [k i hi,norm_zero,mul_zero])]
  push Not at e
  simp [sheet,fun i => pixel_zero (d := d) (e i)]

include hS in
theorem sheet_change (h : LinkBox d) (k : Estimates d r C)
    (hs : 3*reach S < r/2) (hv : 0 < v) (hv' : v ≤ 1) (a : EuclideanSpace ℂ (Cell S))
    (ht : ‖(u:Q)-z‖ < r/2) :
    ‖tapered d v a u - tapered d v a z‖ ≤
      (C*‖(u:Q)-z‖/v)*(‖sheet d a u‖ + ‖sheet d a z‖) := by
  rw [tapered,tapered,← Finset.sum_sub_distrib,sheet_norm hS,sheet_norm hS,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← smul_sub,norm_smul,← mul_add,mul_left_comm _ ‖a p‖]
  exact mul_le_mul_of_nonneg_left (point_change hS h k hs hv hv' p ht) (norm_nonneg _)

end KSVacuum.Atlas
