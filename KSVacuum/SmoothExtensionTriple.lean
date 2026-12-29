import KSVacuum.RegularEstimate
import KSVacuum.SmoothLog

/-!
# Smooth radial cutoff on each free colour triple
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Radial

abbrev Triple := Fin 3 → ℝ
variable {s : ℝ} (hs : 0 < s) (x : Triple)

def lengthSq (x : Triple) := ∑ a, (x a)^2

def cutoff (s : ℝ) (x : Triple) :=
  Real.smoothTransition ((4*s^2 - lengthSq x)/(3*s^2))

def clip (s : ℝ) (x : Triple) := cutoff s x • x

theorem sq_bounds : ‖x‖^2 ≤ lengthSq x ∧ lengthSq x ≤ 3 * ‖x‖^2 := by
  constructor
  · have hx : ‖x‖ ≤ √(lengthSq x) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      apply Real.le_sqrt_of_sq_le
      rw [Real.norm_eq_abs,sq_abs]
      exact single_le_sum (f := fun a => (x a)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    exact (Real.le_sqrt (norm_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)).mp hx
  have h := sum_le_sum (s := univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
  simpa [lengthSq,Real.norm_eq_abs,sq_abs] using h

theorem smooth (s : ℝ) : ContDiff ℝ ∞ (clip s) := by
  have e : ContDiff ℝ ∞ lengthSq := by
    unfold lengthSq
    fun_prop
  have q : ContDiff ℝ ∞ (cutoff s) := by
    apply Real.smoothTransition.contDiff.comp
    fun_prop
  exact q.smul contDiff_id

include hs

theorem clip_inside (u : lengthSq x ≤ s^2) : clip s x = x := by
  rw [clip,cutoff,Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (by positivity)).mpr (by linarith)),one_smul]

theorem clip_outside (u : 4*s^2 ≤ lengthSq x) : clip s x = 0 := by
  rw [clip,cutoff,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) (by positivity)),zero_smul]

theorem clip_small (u : ‖x‖ ≤ s/2) : clip s x = x :=
  clip_inside hs x ((sq_bounds x).2.trans (by nlinarith [norm_nonneg x]))

theorem clip_large (u : 2*s ≤ ‖x‖) : clip s x = 0 :=
  clip_outside hs x (le_trans (by nlinarith) (sq_bounds x).1)

theorem clip_range : ‖clip s x‖ < 2*s := by
  rcases lt_or_ge ‖x‖ (2*s) with h|h
  · rw [clip,norm_smul,Real.norm_eq_abs,cutoff,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt h
  rw [clip_large hs x h,norm_zero]
  positivity

end KSVacuum.Perturbed.Radial
