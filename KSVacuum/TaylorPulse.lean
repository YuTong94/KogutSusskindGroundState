import KSVacuum.Pulse

/-!
# Truncated exponentials for precise controlled evolution

For a segment with norm at most log 2 the coefficient mass is at most
two. Comparing the tail with the exponential at twice the norm gives
an explicit bound geometric in the degree.
-/

noncomputable section
open Finset
namespace KSVacuum.LCU

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  {x : ℝ} {k : ℕ}

def series (A : B) (n : ℕ) := (n.factorial:ℂ)⁻¹ • A^n
def taylor (A : B) (k : ℕ) := ∑ n ∈ range (k+1), series A n
def mass (x : ℝ) (k : ℕ) := ∑ n ∈ range (k+1), x^n/(n.factorial:ℝ)

theorem scalar_sum (x : ℝ) : HasSum (fun n : ℕ => x^n/(n.factorial:ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem mass_nonneg (hx : 0 ≤ x) (k : ℕ) : 0 ≤ mass x k :=
  sum_nonneg fun _ _ => by positivity

theorem mass_budget (hx : 0 ≤ x) (hl : x ≤ Real.log 2) (k : ℕ) : mass x k ≤ 2 := by
  have e := scalar_sum x
  apply (e.summable.sum_le_tsum (range (k+1)) (fun _ _ => by positivity)).trans
  rw [e.tsum_eq]
  exact (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log (by norm_num))

omit [CompleteSpace B] in
theorem series_bound (A : B) (k j : ℕ) :
    ‖series A (j+(k+1))‖ ≤ (1/2:ℝ)^(k+1) *
      ((2*‖A‖)^(j+(k+1))/((j+(k+1)).factorial:ℝ)) := by
  let n := j+(k+1)
  have e : 0 < n := by unfold n; omega
  have h : (1/2:ℝ)^n ≤ (1/2:ℝ)^(k+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left _ _)
  rw [series,norm_smul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_pow_le' A e) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [← mul_div_assoc,← mul_pow,show (1/2:ℝ)*(2*‖A‖) = ‖A‖ by ring,div_eq_inv_mul]

theorem taylor_error {A : B} (ha : ‖A‖ ≤ Real.log 2) (k : ℕ) :
    ‖taylor A k - NormedSpace.exp A‖ ≤ 2*(1/2:ℝ)^k := by
  have s : HasSum (series A) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have e := ((hasSum_nat_add_iff' (k+1)).mpr (scalar_sum (2*‖A‖))).mul_left ((1/2:ℝ)^(k+1))
  have r : Real.exp (2*‖A‖) ≤ 4 := by
    apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))).trans_eq
    rw [two_mul,Real.exp_add,Real.exp_log (by norm_num)]
    norm_num
  rw [norm_sub_rev]
  apply (((hasSum_nat_add_iff' (k+1)).mpr s).norm_le_of_bounded e (series_bound A k)).trans
  apply (mul_le_mul_of_nonneg_left
    (show Real.exp (2*‖A‖)-mass (2*‖A‖) k ≤ 4 from
      (sub_le_self _ (mass_nonneg (by positivity) _)).trans r) (by positivity)).trans_eq
  ring

end KSVacuum.LCU
