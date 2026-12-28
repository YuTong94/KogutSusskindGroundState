import KSVacuum.TaperEnergy
import KSVacuum.ConversionScale

/-!
# The concrete one-link conversion at the scheduled spin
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

open Physical Haar Filter Topology

def stripWidth (S : ℕ) := 1/(S:ℝ)^120

variable {r C : ℝ}

theorem taper_scale (h5 : 5 ≤ S) :
    0 < stripWidth S ∧ stripWidth S ≤ 1 ∧ 2*stripWidth S ≤ mesh S ∧
    6*stripWidth S / mesh S ≤ (1/(S:ℝ)^9)^2 := by
  have hs : 5 ≤ (S:ℝ) := by exact_mod_cast h5
  have h1 : 1 ≤ (S:ℝ) := by linarith
  have h0 := zero_lt_one.trans_le h1
  have h2 : 24 ≤ (S:ℝ)^2 := by nlinarith
  have h20 : 8 ≤ (S:ℝ)^20 := (show (8:ℝ) ≤ 24 by norm_num).trans
    (h2.trans (pow_le_pow_right₀ h1 (by decide)))
  unfold stripWidth mesh
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ h1) |>.trans_eq
    (by norm_num),?_,?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

theorem energy_scale (h5 : 5 ≤ S) (hc : 24*C^2 ≤ (S:ℝ)^22) (a : ℝ) :
    (6*1^2:ℝ)*(2*C/stripWidth S*a)^2 ≤
      ((((2*S^140:ℕ):ℝ))/2)^2 * (1/(S:ℝ)^9*a)^2 := by
  have h0 : 0 < S := by omega
  push_cast
  unfold stripWidth
  calc
    _ = 24*C^2 * ((S:ℝ)^240 * a^2) := by field_simp; ring
    _ ≤ (S:ℝ)^22 * ((S:ℝ)^240 * a^2) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp

namespace LinkBox
variable (h : LinkBox d)

theorem taper_ready (hd : reach S < d) (k : Estimates d r C) (hs : 3*reach S < r/2)
    (h5 : 5 ≤ S) (hc : 24*C^2 ≤ (S:ℝ)^22) : Ready (h.cellMap hS hd) := by
  let e : Edge 1 := ((0,0),Axis.x)
  obtain ⟨hv,hv',hm,hb⟩ := taper_scale h5
  refine ⟨e,fun a => ?_⟩
  obtain ⟨w,t,u⟩ := h.taper_state hS hd k hs hv hv' a (by decide : 0 < 1) e
  refine ⟨_,w,t,?_,u.trans ?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (h.fade_error hS hd hv hm a).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  · simpa only [Nat.cast_one] using energy_scale h5 hc ‖a‖

theorem ready_eventually :
    ∀ᶠ S : ℕ in atTop, ∃ (hS : 2 ≤ S) (hd : reach S < d), Ready (h.cellMap hS hd) := by
  obtain ⟨r,C,k⟩ := h.estimates
  have ht : Tendsto (fun S : ℕ => reach S) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have p := k.pos
  filter_upwards [eventually_ge_atTop 5,ht.eventually (gt_mem_nhds h.pos),
    ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < r/6)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (24*C^2))] with S h5 hd hr hc
  have hs : 2 ≤ S := by omega
  have h1 : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  exact ⟨hs,hd,h.taper_ready hs hd k (by linarith) h5
    (hc.trans (le_self_pow₀ h1 (by decide)))⟩

end LinkBox
end KSVacuum.Atlas
