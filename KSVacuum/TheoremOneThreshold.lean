import KSVacuum.FiberReduction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
The time threshold in §3 of Theorem1Audit.tex.

The time and the envelope bound below are unconditional. The last
theorem takes the actual microscopic fiber estimates as an input.
The estimates below also expose both time intervals and the count split.
-/

noncomputable section
open Real
namespace KSVacuum.TheoremOne
open Oscillator

private theorem exp_neg_one_bound : exp (-1) ≤ 2/5 :=
  exp_neg_one_lt_d9.le.trans (by norm_num)

/-- Sum a rational majorant for the shell series in HeatModes. -/
theorem heat_cap_one : heatCap 1 ≤ 4096 := by
  have h : ‖(2/5 : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg (by norm_num)]; norm_num
  have hs := (((hasSum_sq_mul_geometric_of_norm_lt_one h).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one h).mul_left 2)).add
      (hasSum_geometric_of_norm_lt_one h)).mul_left 512
  unfold heatCap
  refine ((shell_summable zero_lt_one).tsum_le_tsum (g := _) ?_ hs.summable).trans ?_
  · intro k
    unfold shell
    rw [mul_comm (-1 : ℝ), exp_natCast_mul]
    calc
      _ ≤ 512 * ((k:ℝ)+1)^2 * (2/5)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le exp_neg_one_bound k)
          (by positivity)
      _ = _ := by ring
  · rw [hs.tsum_eq]
    norm_num

theorem envelope_at_forty (t : ℝ) (ht : 40 ≤ t) :
    envelope 1 (2/5) t ≤ 11/10 := by
  have hn : exp (-((t-1)*(2/5))) ≤ ((2:ℝ)/5)^15 := by
    calc
      _ ≤ exp ((↑(15:ℕ) : ℝ) * (-1)) := exp_le_exp.mpr (by push_cast; linarith)
      _ = exp (-1)^15 := exp_natCast_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le exp_neg_one_bound _
  have hd : (1:ℝ)/4 ≤ 1 - exp (-1*(2/5)) := by
    rw [neg_one_mul, exp_neg]
    have e : (exp (2/5))⁻¹ ≤ (3:ℝ)/4 :=
      (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by linarith [add_one_le_exp ((2:ℝ)/5)])
    linarith
  have hr : rate 1 (2/5) t ≤ ((2:ℝ)/5)^15 / (1/4) :=
    div_le_div₀ (by positivity) hn (by norm_num) hd
  have he : rate 1 (2/5) t * heatCap 1 ≤ 1/16 := by
    refine (mul_le_mul hr heat_cap_one (heatCap_pos zero_lt_one).le (by positivity)).trans ?_
    norm_num
  unfold envelope
  refine (exp_le_exp.mpr he).trans ?_
  exact (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/16)
    (by norm_num)).trans (by norm_num)

/-- A concrete threshold for the two retained periods. -/
def forty : Threshold where
  T := 40
  pos := by norm_num
  estimate := envelope_at_forty

theorem rational_floor : (1:ℝ)/60 < log 2 / 41 := by
  linarith [log_two_gt_d9]

theorem forty_periods {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/32) :
    let n := forty.periods δ
    0 < n ∧ 32 ∣ n ∧ (n:ℝ) * δ ∈ Set.Icc (40:ℝ) 41 ∧
      ((2*n:ℕ):ℝ) * δ ∈ Set.Icc (80:ℝ) 82 := by
  obtain ⟨p,q⟩ := forty.allowed hd
  have l : (40:ℝ) ≤ (forty.periods δ:ℝ) * δ := (forty.time_bounds hd).1
  have r : (forty.periods δ:ℝ) * δ < 40 + 32*δ := (forty.time_bounds hd).2
  refine ⟨p,q,⟨l,by linarith⟩,?_⟩
  simp only [Set.mem_Icc,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> linarith

theorem forty_lower {q : Threshold} (ht : q.T = forty.T) :
    min (7/10) (Weak.gapBound q) = log 2 / 41 := by
  rw [Weak.gapBound,ht]
  change min (7/10) (log 2 / ((40:ℝ)+1)) = _
  norm_num
  linarith [log_two_lt_d9]

theorem small_box_of_histories {m : ℕ} {hm : 1 < m}
    (hm' : 36 ≤ m) (w : Physical.Microscopic.WeakInput hm) (ht : w.q.T = forty.T) :
    Weak.small (fun x => ∀ {N : ℕ} (d : Size N),
      log 2 / 41 ≤ Physical.gap d.pos hm x 1) := by
  simpa only [forty_lower ht] using w.weak_gap hm'

theorem small_box_of_fiber {m : ℕ} {hm : 1 < m}
    (hm' : 36 ≤ m) (w : Physical.Microscopic.FiberInput hm) (ht : w.q.T = forty.T) :
    Weak.small (fun x => ∀ {N : ℕ} (d : Size N),
      log 2 / 41 ≤ Physical.gap d.pos hm x 1) :=
  small_box_of_histories hm' w.weak ht

/-- The small-count branch needs no estimates on regular histories. -/
theorem small_count_floor {m : ℕ} (hm : 1 < m) (hm' : 36 ≤ m) :
    Weak.small (fun x => ∀ {N : ℕ} (d : Size N), (N:ℝ) < (m:ℝ)^2*Weak.R x^2 →
      log 2 / 41 ≤ Physical.gap d.pos hm x 1) := by
  apply (Physical.small_count hm hm').mono
  intro x _ _ h N d t
  exact (show log 2 / 41 ≤ 7/10 by linarith [log_two_lt_d9]).trans
    (h d.pos (by have := d.four; omega) t)

end KSVacuum.TheoremOne
