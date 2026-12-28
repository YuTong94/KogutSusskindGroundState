import KSVacuum.PacketOverlap
import KSVacuum.Fidelity

/-!
# Norm error of digitizing a smooth correlated wave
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

theorem normalized_improves {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v z : E} (hv : ‖v‖ ≤ 1) (he : 0 ≤ (⟪z,v⟫_ℂ).re) :
    ‖unitVector v‖ ≤ 1 ∧ (⟪z,v⟫_ℂ).re ≤ (⟪z,unitVector v⟫_ℂ).re := by
  by_cases h : v = 0
  · simp [h,unitVector]
  refine ⟨(unitVector_unit h).le,?_⟩
  rw [unitVector,inner_smul_right,← Complex.ofReal_inv,Complex.re_ofReal_mul]
  exact le_mul_of_one_le_left he (one_le_inv₀ (norm_pos_iff.mpr h) |>.mpr hv)

def bulk (S : ℕ) := 1/(S:ℝ)^48

include hn hS hN in
theorem bulk_scale {c : ℝ} (hs : 8 ≤ S) (hp : 0 < c) (hc : c⁻¹ ≤ S) :
    1/(S:ℝ)^99 ≤ bulk S ∧ bulk S ≤ reach S ∧ 0 < bulk S ∧
    1/(S:ℝ)^99 * bulk S ≤ (c/(S:ℝ)^129) * (1/(S:ℝ)^17) ∧
    Fintype.card (Label N)*(63/(S:ℝ)^124) / bulk S^2 ≤ 1/(S:ℝ)^17 ∧
    1/(S:ℝ)^17 ≤ 1 ∧ 4*(1/(S:ℝ)^17) ≤ (1/(S:ℝ)^8)^2 := by
  have a : 8 ≤ (S:ℝ) := by exact_mod_cast hs
  have b : 1 ≤ (S:ℝ) := by linarith
  have k := zero_lt_one.trans_le b
  have z : 378 ≤ (S:ℝ)^9 := (by norm_num : (378:ℝ) ≤ 8^9).trans (pow_le_pow_left₀ (by norm_num) a _)
  unfold bulk reach
  refine ⟨one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ b (by decide)),?_,
    by positivity,?_,?_,(div_le_one (by positivity)).mpr (one_le_pow₀ b),?_⟩
  · field_simp
    exact a.trans (le_self_pow₀ b (by decide))
  · field_simp
    simpa only [one_div] using (inv_le_iff_one_le_mul₀ hp).mp hc
  · apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (label_count hn hS hN) (by positivity)) (sq_nonneg _)).trans
    field_simp
    linarith
  · field_simp
    linarith

namespace Window
variable (w : Window N (bulk S)) {c : ℝ}

include hn hN in
theorem distance (k : Range T (c/(S:ℝ)^129) (63/(S:ℝ)^124)) (hv : reach S < d)
    (hs : 8 ≤ S) (hp : 0 < c) (hc : c⁻¹ ≤ S) :
    ‖w.packet h k - boxes hS h hv T‖ ≤ 1/(S:ℝ)^8 ∧
    ‖unitVector (w.packet h k) - boxes hS h hv T‖ ≤ 1/(S:ℝ)^8 := by
  obtain ⟨hr,ht,ha,hb,hl,hd,hz⟩ := bulk_scale hn hS hN hs hp hc
  have t := w.overlap hn hS hN h k hv hr ht ha hb hd
  have p := sub_nonneg.mpr hd
  have a := (mul_le_mul_of_nonneg_left (sub_le_sub_left hl 1) p).trans t
  have k₁ := w.packet_norm h k
  have q := normalized_improves k₁ ((mul_nonneg p p).trans a)
  have err (v : Joint (Free N)) (b : ‖v‖ ≤ 1)
      (e : (⟪boxes hS h hv T,w.packet h k⟫_ℂ).re ≤ (⟪boxes hS h hv T,v⟫_ℂ).re) :
      ‖v - boxes hS h hv T‖ ≤ 1/(S:ℝ)^8 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ)]
    change _ - 2 * (⟪boxes hS h hv T,v⟫_ℂ).re + _ ≤ _
    nlinarith [a.trans e,pow_le_pow_left₀ (norm_nonneg _) b 2,
      pow_le_pow_left₀ (norm_nonneg _) (boxes_norm (T := T) hS h hv) 2]
  exact ⟨err _ k₁ le_rfl,err _ q.1 q.2⟩

end Window
end KSVacuum.Atlas
