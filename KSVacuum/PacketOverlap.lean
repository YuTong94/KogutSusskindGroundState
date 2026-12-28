import KSVacuum.GaussianPacket

/-!
# Coherent comparison of smooth and digitized Gaussian waves
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas
open Initialization Initialization.Cells Haar
set_option maxRecDepth 6000

variable {S N : ℕ} (hn : 0 < N) (hS : 2 ≤ S) (hN : N ≤ S)

open Physical.Tensor
variable {d : ℝ}

variable {T : Residual N →ₗ[ℝ] Residual N} {R l u δ : ℝ}
  (h : LinkBox d) (k : Range T l u)

def boxes (hd : reach S < d) (T : Residual N →ₗ[ℝ] Residual N) :=
  assemble (ι := Free N) (fun _ => h.cellMap hS hd)
    (clean ((chartGrid hS).rounded T).amp)

theorem boxes_norm (hd : reach S < d) : ‖boxes hS h hd T‖ ≤ 1 := by
  rw [boxes,assemble_norm]
  exact (clean_norm _).trans_eq (Law.amp_norm _)

theorem width_nn (S N : ℕ) : 0 ≤ width S N := by unfold width weight; positivity

namespace Window
variable (w : Window N R)

def piece (p : Clean N S) := Real.sqrt ((normal T).real (region p)) *
  (width S N * ∫ x in region p, w.profile k x)

theorem piece_nn (p : Clean N S) : 0 ≤ w.piece k p :=
  mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (width_nn S N)
    (integral_nonneg fun x => (w.profile_mem k x).1))

theorem inner_boxes (hd : reach S < d) :
    ⟪boxes hS h hd T,w.packet h k⟫_ℂ = ↑(∑ p : Clean N S, w.piece k p) := by
  rw [boxes,assemble,sum_inner,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [inner_smul_left,w.packet_pair hS h k hd]
  change starRingEnd ℂ (↑(Real.sqrt (((chartGrid hS).rounded T).mass (store p)))) * _ = _
  rw [region_mass hS T,Complex.conj_ofReal,← Complex.ofReal_mul]
  rfl

include hn hS hN in
theorem piece_bound {p : Clean N S} (hp : p ∈ central R)
    (hr : 1/(S:ℝ)^99 ≤ R) (hc : 1/(S:ℝ)^99*R ≤ l*δ) (hd : δ ≤ 1) :
    (1-δ)*(normal T).real (region p) ≤ w.piece k p := by
  have r := fun x (hx : x ∈ region p) => central_small hn hS hN hp hr hx
  have e : (∫ x in region p, w.profile k x) = ∫ x in region p, k.amplitude x := by
    apply setIntegral_congr_fun (region_meas hS p)
    intro x hx
    rw [profile,w.center x (r x hx),one_mul]
  rw [piece,e]
  exact k.rms (region_meas hS p) (region_finite p) (width_nn S N) (width_eq hS p)
    (fun x hx y hy => k.variation (r x hx) (r y hy) (diameter hn hS hN hx hy) hc) hd

include hn hS hN in
theorem overlap (hv : reach S < d) (hr : 1/(S:ℝ)^99 ≤ R) (ht : R ≤ reach S)
    (hp : 0 < R) (hc : 1/(S:ℝ)^99*R ≤ l*δ) (hd : δ ≤ 1) :
    (1-δ) * (1-Fintype.card (Label N)*u/R^2) ≤
      (⟪boxes hS h hv T,w.packet h k⟫_ℂ).re := by
  rw [w.inner_boxes,Complex.ofReal_re]
  apply (mul_le_mul_of_nonneg_left (central_mass hS k hp ht) (sub_nonneg.mpr hd)).trans
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun p hp => w.piece_bound hn hS hN k hp hr hc hd)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => w.piece_nn k p)

end Window
end KSVacuum.Atlas
