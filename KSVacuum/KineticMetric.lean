import KSVacuum.MotionMatrix

/-!
# Uniform kinetic metric comparison in the actual gauge frame
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

variable (U : Config N) (i : Generator N)

variable {K s t : ℝ}

theorem square_shift (ht : 0 < t) (hb : t ≤ 1) (a b : ℂ) :
    t * |‖b‖^2 - ‖a‖^2| ≤ t^2 * ‖a‖^2 + 2 * ‖b-a‖^2 := by
  have w : |‖b‖^2 - ‖a‖^2| ≤ ‖b-a‖ * (‖b-a‖ + 2*‖a‖) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg b) (norm_nonneg a))]
    rw [mul_comm (‖b‖ + ‖a‖)]
    have e : ‖b‖ ≤ ‖b-a‖ + ‖a‖ := by simpa using norm_add_le (b-a) a
    exact mul_le_mul (abs_norm_sub_norm_le b a) (by linarith) (by positivity) (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left w ht.le).trans
  linarith only [sq_nonneg (t*‖a‖-‖b-a‖),mul_le_mul_of_nonneg_right hb (sq_nonneg ‖b-a‖)]

theorem sum_shift {ι : Type} [Fintype ι] (ht : 0 < t) (hb : t ≤ 1) (a b : ι → ℂ) :
    t * |(∑ i, ‖b i‖^2) - ∑ i, ‖a i‖^2| ≤
      t^2 * (∑ i, ‖a i‖^2) + 2 * ∑ i, ‖b i-a i‖^2 := by
  rw [← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht.le).trans
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => square_shift ht hb _ _

def moved (L : Residual N →L[ℝ] ℂ) := ∑ i, ‖L (motion hn U i)‖^2

theorem metric (hm : 1 < m) (h : LogBound K) (b : fitted hn s U)
    (ht : 0 < t) (hb : t ≤ 1) (hs : 0 < s) (ht' : 1728*K*(N:ℝ)^5*s ≤ t)
    (L : Residual N →L[ℝ] ℂ) :
    |moved hn U L - along hn hm L| ≤ 3*t * along hn hm L := by
  have p : 0 ≤ along hn hm L := sum_nonneg fun _ _ => sq_nonneg _
  have k : 0 ≤ K := zero_le_one.trans h.pos
  have e := (differential_test hn U h b hm L).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht' 2) p)
  have w := sum_shift ht hb (fun j => L (raw hn (based hn U) (axis j)))
    (fun j => L (motion hn U j))
  rw [tight_frame hn (based hn U) hm L] at w
  apply le_of_mul_le_mul_left _ ht
  exact w.trans (by linarith only [e])

end KSVacuum.Physical.Slice
