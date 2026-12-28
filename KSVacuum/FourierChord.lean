import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourier phases and distance from the wraparound point

The linear lower bound on the chord follows from concavity of sine.
It gives both the cancellation identity for different Fourier modes
and a uniform off-peak estimate.
-/

noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace KSVacuum.Measurement.Fourier

def turn (x : ℝ) := Complex.exp (Complex.I * ((2*π*x:ℝ):ℂ))

theorem norm_turn (x : ℝ) : ‖turn x‖ = 1 := by
  rw [turn,mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  simp only [turn,mul_add,Complex.ofReal_add,Complex.exp_add]

theorem turn_neg (x : ℝ) : turn (-x) = conj (turn x) := by
  simp only [turn,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    mul_neg,Complex.ofReal_neg,neg_mul]

theorem turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_nat (n : ℕ) (x : ℝ) : turn (n*x) = turn x ^ n := by
  induction n with
  | zero => simp [turn_zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,turn_add,ih,pow_succ]

theorem turn_integer (n : ℕ) : turn n = 1 := by
  have h : turn 1 = 1 := by
    rw [turn,mul_one,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_comm,Complex.exp_two_pi_mul_I]
  simpa only [mul_one,h,one_pow] using turn_nat n 1

theorem sin_lower {x δ : ℝ} (hx : δ ≤ x) (hx' : x ≤ 1-δ) (hδ : 0 ≤ δ) :
    2*δ ≤ sin (π*x) := by
  by_cases h : x ≤ 1/2
  · have k := le_sin_mul (x := 2*x) (by linarith) (by linarith)
    rw [show π/2*(2*x) = π*x by ring] at k
    exact (by linarith : 2*δ ≤ 2*x).trans k
  have k := le_sin_mul (x := 2*(1-x)) (by linarith) (by linarith)
  rw [show π/2*(2*(1-x)) = π-π*x by ring,sin_pi_sub] at k
  exact (by linarith : 2*δ ≤ 2*(1-x)).trans k

theorem chord {x δ : ℝ} (hx : δ ≤ |x|) (hx' : |x| ≤ 1-δ) (hδ : 0 ≤ δ) :
    4*δ ≤ ‖turn x - 1‖ := by
  rw [turn,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*π*x/2 = π*x by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have e := sin_lower hx hx' hδ
  have h : sin (π*|x|) ≤ |sin (π*x)| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]; exact le_abs_self _
    · rw [abs_of_nonpos h,mul_neg,sin_neg]; exact neg_le_abs _
  linarith

theorem turn_ne_one {x : ℝ} (h : x ≠ 0) (h' : |x| < 1) : turn x ≠ 1 := by
  have a : 0 < min |x| (1-|x|) := lt_min (abs_pos.mpr h) (sub_pos.mpr h')
  have b := chord (min_le_left |x| (1-|x|)) (by linarith [min_le_right |x| (1-|x|)]) a.le
  exact sub_ne_zero.mp (norm_pos_iff.mp ((by positivity : 0 < 4*min |x| (1-|x|)).trans_le b))

theorem geometric (M : ℕ) (x : ℝ) :
    (∑ j : Fin M, turn (j.val*x)) * (turn x - 1) = turn (M*x) - 1 := by
  simp_rw [turn_nat]
  rw [← sum_range,geom_sum_mul]

end KSVacuum.Measurement.Fourier
