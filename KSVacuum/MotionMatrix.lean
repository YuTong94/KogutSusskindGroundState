import KSVacuum.VelocityEstimate

/-!
# A Hilbert-Schmidt error bound for the residual differential
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

variable (U : Config N) (i : Generator N)

variable {K s : ℝ}

def fitted (s : ℝ) (U : Config N) :=
  ∃ z : Residual N, Haar.fix hn U = Atlas.expArray z ∧ ‖(coordinates hn).symm z‖ ≤ 2*s

theorem small_motion (h : LogBound K) (b : fitted hn s U) (j : Label N) :
    ‖(motion hn U i - raw hn (based hn U) (axis i)) j‖ ≤
      288 * K * (N:ℝ)^3 * s := by
  have k : 0 ≤ K := zero_le_one.trans h.pos
  obtain ⟨z,t,hz⟩ := b
  apply (column_error hn U i h j.1 j.2).trans
  rw [t,Atlas.expArray]
  have e := (group_norm z j.1).trans ((radius_estimate hn z).trans
    (mul_le_mul_of_nonneg_left hz (by positivity)))
  apply (mul_le_mul_of_nonneg_left ((Atlas.rotate_gap _).trans
    (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 3))) (by positivity : 0 ≤ 6*K*N)).trans_eq
  ring

theorem differential_error (h : LogBound K) (b : fitted hn s U) :
    (∑ i, ‖motion hn U i - raw hn (based hn U) (axis i)‖^2) ≤
      (1728 * K * (N:ℝ)^5 * s)^2 := by
  let B := 288 * K * (N:ℝ)^3 * s
  have e (i : Generator N) : ‖motion hn U i - raw hn (based hn U) (axis i)‖^2 ≤
      6 * (N:ℝ)^2 * B^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (sum_le_card_nsmul _ _ (B^2) (fun j _ => pow_le_pow_left₀ (norm_nonneg _)
      (small_motion hn U i h b j) _)).trans ?_
    rw [card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (label_count hn) (sq_nonneg _)
  apply (sum_le_card_nsmul _ _ _ (fun i _ => e i)).trans_eq
  rw [card_univ,nsmul_eq_mul,generator_count]
  push_cast
  unfold B
  ring

theorem differential_test (h : LogBound K) (b : fitted hn s U) (hm : 1 < m)
    (L : Residual N →L[ℝ] ℂ) :
    (∑ i, ‖L (motion hn U i) - L (raw hn (based hn U) (axis i))‖^2) ≤
       (1728 * K * (N:ℝ)^5 * s)^2 * along hn hm L := by
  simp_rw [← map_sub]
  refine (sum_le_sum (fun i _ => along_bound hn hm L _)).trans ?_
  rw [← mul_sum,mul_comm]
  exact mul_le_mul_of_nonneg_right (differential_error hn U h b)
    (sum_nonneg fun _ _ => sq_nonneg _)

end KSVacuum.Physical.Slice
