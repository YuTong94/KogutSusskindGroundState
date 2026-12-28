import KSVacuum.HopfInvariant

/-!
# Haar moments of the first squared complex coordinate
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

def test (i : Bool) (n : ℕ) (q : GroupQ) := t q ^ n * cross i q

def speed (i : Bool) (n : ℕ) (q : GroupQ) :=
  n * t q ^ (n-1) * (2 * cross i q) * cross i q + t q ^ n * (1-2*t q)

theorem test_deriv (i : Bool) (n : ℕ) (q : GroupQ) (x : ℝ) :
    HasDerivAt (fun y => test i n (mix i y*q)) (speed i n (mix i x*q)) x := by
  obtain ⟨h,k⟩ := der_mix i q x
  exact (h.pow _).mul k

theorem speed_continuous (i : Bool) (n : ℕ) : Continuous (speed i n) := by
  unfold speed
  fun_prop

theorem speed_mean (i : Bool) (n : ℕ) : ∫ q, speed i n q ∂probability = 0 :=
  invariant i (test i n) (speed i n) ((continuous_t.pow n).mul (continuous_cross i))
    (speed_continuous i n) (test_deriv i n)

theorem speed_sum (n : ℕ) (q : GroupQ) :
    speed false n q + speed true n q =
      2*((n:ℝ)+1) * t q^n - 2*((n:ℝ)+2) * t q^(n+1) := by
  have h : (n:ℝ) * t q ^ (n-1) * t q = n * t q^n := by
    cases n with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel,pow_succ,mul_assoc]
  unfold speed
  rw [pow_succ]
  linear_combination 2 * n * t q ^ (n-1) * cross_sq q + 2 * (1-t q) * h

theorem moment_step (n : ℕ) :
    ((n:ℝ)+2) * (∫ q, t q^(n+1) ∂probability) =
      ((n:ℝ)+1) * (∫ q, t q^n ∂probability) := by
  have e : ∫ q, speed false n q + speed true n q ∂probability = 0 := by
    rw [integral_add (int_compact (speed_continuous _ _)) (int_compact (speed_continuous _ _)),
      speed_mean,speed_mean,zero_add]
  simp_rw [speed_sum] at e
  have l (k : ℕ) : Integrable (fun q => t q ^ k) probability := int_compact (continuous_t.pow _)
  rw [integral_sub ((l _).const_mul _) ((l _).const_mul _),
    integral_const_mul,integral_const_mul] at e
  linarith only [e]

theorem moment (n : ℕ) : ∫ q, t q^n ∂probability = 1/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n h =>
    have e := moment_step n
    rw [h,mul_one_div,div_self (by positivity)] at e
    rw [Nat.cast_succ,add_assoc,one_add_one_eq_two,eq_div_iff (by positivity),mul_comm,e]

end KSVacuum.Quadrature.Hopf
