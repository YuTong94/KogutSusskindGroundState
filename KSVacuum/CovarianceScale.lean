import KSVacuum.SchurVariance
import KSVacuum.RampSpeed

/-!
# Conditional parameters at the initial coupling

The tree estimate in this development gives S^−124 for the upper
covariance bound and S³ for the mean coefficient, slightly sharper
than the loose schedule requires.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum.Initialization
open Physical.Ramp

variable {m N S : ℕ} {X : ℝ}

def floorConstant (m : ℕ) (X : ℝ) := X/(1+X)/2/(3+6*(m:ℝ))

theorem floor_pos (hX : 0 < X) (m : ℕ) : 0 < floorConstant m X := by
  unfold floorConstant
  positivity

set_option maxRecDepth 5000 in
theorem scaled_covariance (hn : 0 < N) (hm : 1 < m) (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S) :
    Range (covariance hn hm (initial X S)) (floorConstant m X/(S:ℝ)^129) (63/(S:ℝ)^124) := by
  have hp : 0 < (S:ℝ) := by exact_mod_cast (show 0 < S by omega)
  have nt : (N:ℝ) ≤ S := by exact_mod_cast hN
  have hv := (initial_range hX hS).1
  have h := covariance_range hn hm hv
  have l : floorConstant m X/(S:ℝ)^129 ≤ low m N (initial X S) := by
    rw [show floorConstant m X/(S:ℝ)^129 = initial X S/2*((3+6*(m:ℝ))*S)⁻¹ by
      unfold floorConstant initial
      field_simp]
    unfold low
    gcongr
  have b : high N (initial X S) ≤ 63/(S:ℝ)^124 := by
    calc
      _ ≤ 63*(1/(S:ℝ)^128)*(S:ℝ)^4 := by
        unfold high initial
        gcongr
        · norm_num
        · exact (div_le_one (by positivity)).mpr (by linarith)
      _ = _ := by field_simp
  exact ⟨div_pos (floor_pos hX m) (by positivity),h.symm,fun z =>
    (mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans (h.lower z),fun z =>
    (h.upper z).trans (mul_le_mul_of_nonneg_right b (sq_nonneg _))⟩

set_option maxRecDepth 5000 in
theorem conditional_bounds (hn : 0 < N) (hm : 1 < m) (hX : 0 < X) (hS : 2 ≤ S)
    (hN : N ≤ S) (V : Submodule ℝ (Residual N)) {e : Residual N} (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) :
    let T := covariance hn hm (initial X S)
    ∃ a, Regression T V e a ∧
      ‖a‖ ≤ Real.sqrt (63/floorConstant m X) * (S:ℝ)^3 ∧
      (Real.sqrt (variance T e a))⁻¹ ≤ Real.sqrt (1/floorConstant m X) * (S:ℝ)^65 := by
  have h := scaled_covariance hn hm hX hS hN
  have hs : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have ht := zero_lt_one.trans_le hs
  have hp := floor_pos hX m
  obtain ⟨a,r,_⟩ := h.regression V e
  obtain ⟨l,_,b⟩ := r.schur h he ho
  have hv := h.pos.trans_le l
  refine ⟨a,r,?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul]
    apply b.trans
    calc
      _ = 63/floorConstant m X * (S:ℝ)^5 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide)) (by positivity)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [inv_pow,Real.sq_sqrt hv.le,mul_pow,Real.sq_sqrt (by positivity),← pow_mul]
    apply (inv_anti₀ h.pos l).trans
    rw [inv_div,div_eq_inv_mul,one_div]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide)) (by positivity)

end KSVacuum.Initialization
