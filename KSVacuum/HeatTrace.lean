import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-time heat-trace inequalities

The levels are listed with multiplicity. Positivity of the gap is a
conclusion of a trace comparison, never a requirement on the sequence.
This file works directly with infinite sums.
-/

noncomputable section
open Real
namespace KSVacuum

/-- Spectral data of a discrete heat-trace-class Hamiltonian. -/
structure HeatSpectrum where
  level : ℕ → ℝ
  ordered : Monotone level
  heat : ∀ t : ℝ, 0 < t → Summable (fun n => exp (-t * level n))

namespace HeatSpectrum
variable (S : HeatSpectrum) {t s : ℝ}

def gap : ℝ := S.level 1 - S.level 0

def Z (t : ℝ) : ℝ := ∑' n, exp (-t * S.level n)

def Q (t : ℝ) : ℝ := ∑' n, exp (-t * (S.level n - S.level 0))

def logZ (t : ℝ) : ℝ := log (S.Z t)

def defect (t : ℝ) : ℝ := 2 * S.logZ t - S.logZ (2*t)

theorem gap_nonneg : 0 ≤ S.gap := sub_nonneg.mpr (S.ordered (Nat.zero_le _))

theorem Z_pos (ht : 0 < t) : 0 < S.Z t :=
  (S.heat t ht).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

theorem weight_shift (t : ℝ) (n : ℕ) : exp (-t * (S.level n - S.level 0)) =
    exp (t * S.level 0) * exp (-t * S.level n) := by
  rw [← exp_add]
  congr 1
  ring

theorem summable_shift (ht : 0 < t) :
    Summable (fun n => exp (-t * (S.level n - S.level 0))) := by
  simp only [S.weight_shift]
  exact (S.heat t ht).mul_left _

theorem Q_eq (t : ℝ) : S.Q t = exp (t * S.level 0) * S.Z t := by
  simp only [Q, Z, S.weight_shift, tsum_mul_left]

theorem Q_exp (ht : 0 < t) : S.Q t = exp (t * S.level 0 + S.logZ t) := by
  rw [S.Q_eq, exp_add, logZ, exp_log (S.Z_pos ht)]

theorem Q_lower (ht : 0 < t) : 1 + exp (-t * S.gap) ≤ S.Q t := by
  have e := (S.summable_shift ht).sum_le_tsum {0,1} (fun _ _ => (exp_pos _).le)
  simpa [gap,Q] using e

theorem Q_ge_one (ht : 0 < t) : 1 ≤ S.Q t :=
  (le_add_of_nonneg_right (exp_pos _).le).trans (S.Q_lower ht)

theorem Q_antitone (ht : 0 < t) (hs : t ≤ s) : S.Q s ≤ S.Q t := by
  apply (S.summable_shift (ht.trans_le hs)).tsum_le_tsum _ (S.summable_shift ht)
  intro n
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs)
    (sub_nonneg.mpr (S.ordered (Nat.zero_le n))))

theorem log_ground_lower (ht : 0 < t) : -t * S.level 0 ≤ S.logZ t := by
  have e := S.Q_ge_one ht
  rw [S.Q_exp ht, ← exp_zero, exp_le_exp] at e
  linarith

theorem log_ground_upper (ht : 0 < t) {C : ℝ} (h : S.Q t ≤ C) :
    S.logZ t ≤ log C - t * S.level 0 := by
  have hp := lt_of_lt_of_le zero_lt_one ((S.Q_ge_one ht).trans h)
  rw [S.Q_exp ht] at h
  have e := exp_le_exp.mp (h.trans_eq (exp_log hp).symm)
  linarith

theorem ratio_eq (ht : 0 < t) : exp (S.defect t) = S.Z t ^ 2 / S.Z (2*t) := by
  rw [defect, exp_sub, two_mul, exp_add, logZ, logZ, exp_log (S.Z_pos ht),
    exp_log (S.Z_pos (by positivity)), sq]

theorem shifted_le_ratio (ht : 0 < t) : S.Q t ≤ exp (S.defect t) := by
  have e := S.Q_antitone ht (show t ≤ 2*t by linarith)
  rw [S.Q_exp (by positivity), S.Q_exp ht, exp_le_exp] at e
  rw [S.Q_exp ht, exp_le_exp, defect]
  linarith

theorem two_time (ht : 0 < t) :
    1 + exp (-t * S.gap) ≤ S.Z t ^ 2 / S.Z (2*t) := by
  rw [← S.ratio_eq ht]
  exact (S.Q_lower ht).trans (S.shifted_le_ratio ht)

/-- Compact-volume scalar cancellation. The same extensive term A must
occur at both times. -/
theorem compact_bound (ht : 0 < t) {A C D : ℝ}
    (h : S.logZ t ≤ t*A + C) (k : 2*t*A - D ≤ S.logZ (2*t)) :
    S.Q t ≤ exp (2*C+D) := by
  apply (S.shifted_le_ratio ht).trans (exp_le_exp.mpr _)
  unfold defect
  linarith

theorem gap_of_small_ratio (ht : 0 < t) (h : exp (S.defect t) ≤ 3/2) :
    log 2 / t ≤ S.gap := by
  have e := (S.Q_lower ht).trans ((S.shifted_le_ratio ht).trans h)
  have h' : exp (-t * S.gap) ≤ exp (-log 2) := by
    rw [exp_neg, exp_log (by norm_num : (0:ℝ) < 2)]
    linarith
  rw [exp_le_exp] at h'
  rw [div_le_iff₀ ht]
  linarith

/-- The log errors need only have the displayed signs. -/
theorem compare_defect (G : HeatSpectrum) {A e d : ℝ}
    (ht : S.logZ t ≤ t*A + G.logZ t + e)
    (h₂ : 2*t*A + G.logZ (2*t) - d ≤ S.logZ (2*t)) :
    S.defect t ≤ G.defect t + (2*e+d) := by
  unfold defect
  linarith

theorem defect_of_shift (ht : 0 < t) {C : ℝ} (h : S.Q t ≤ C) :
    S.defect t ≤ 2*log C := by
  unfold defect
  linarith [S.log_ground_upper ht h, S.log_ground_lower (show 0 < 2*t by positivity)]

/-- Quantitative version of the last paragraph of §6. Errors of 1/20
per time suffice. Only the reference shifted trace at the shorter time
needs an upper bound. -/
theorem small_box_gap (G : HeatSpectrum) (ht : 0 < t) {T A e d : ℝ}
    (ht' : t ≤ T) (hg : G.Q t ≤ 11/10)
    (h₁ : S.logZ t ≤ t*A + G.logZ t + e)
    (h₂ : 2*t*A + G.logZ (2*t) - d ≤ S.logZ (2*t))
    (herr : 2*e+d ≤ 3/20) : log 2 / T ≤ S.gap := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  apply (div_le_div_of_nonneg_left hlog.le ht ht').trans
  apply S.gap_of_small_ratio ht
  have e₁ := S.compare_defect G h₁ h₂
  have e₂ := G.defect_of_shift ht hg
  apply (exp_le_exp.mpr (show S.defect t ≤ 2*log (11/10) + 3/20 by linarith)).trans
  rw [exp_add, two_mul, exp_add, exp_log (by norm_num : (0:ℝ) < 11/10)]
  linarith [exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 3/20) (by norm_num)]

end HeatSpectrum
end KSVacuum
