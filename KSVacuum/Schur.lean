import KSVacuum.HeatTrace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Exponential conjugation of a Hessian

Elementary finite sums give the row and column test in arbitrary
dimension. The estimates can be used for principal submatrices and
averages, with only their common constants.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Cube.Matrix
variable {ι : Type*} [Fintype ι] {A H : ι → ι → ℝ} {c L : ℝ}

def act (H : ι → ι → ℝ) (x : ι → ℝ) (i : ι) := ∑ j, H i j * x j

def Lower (H : ι → ι → ℝ) (c : ℝ) : Prop :=
  ∀ x : ι → ℝ, c * ∑ i, (x i)^2 ≤ ∑ i, x i * act H x i

structure Schur (A : ι → ι → ℝ) (L : ℝ) : Prop where
  row : ∀ i, ∑ j, |A i j| ≤ L
  col : ∀ j, ∑ i, |A i j| ≤ L

theorem bilinear (h : Schur A L) (x y : ι → ℝ) :
    2*|∑ i, x i * act A y i| ≤ L * (∑ i, (x i)^2) + L * (∑ j, (y j)^2) := by
  have e (i j : ι) :
      2*|x i * (A i j * y j)| ≤ |A i j| * x i ^ 2 + |A i j| * y j ^ 2 := by
    simp only [abs_mul]
    have hk : 2 * |x i| * |y j| ≤ x i ^ 2 + y j ^ 2 := by
      nlinarith [sq_nonneg (|x i| - |y j|),sq_abs (x i),sq_abs (y j)]
    linarith only [mul_le_mul_of_nonneg_left hk (abs_nonneg (A i j))]
  have hx : (∑ i, ∑ j, |A i j| * x i ^ 2) ≤ L * ∑ i, x i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h.row _) (sq_nonneg _)
  have hy : (∑ i, ∑ j, |A i j| * y j ^ 2) ≤ L * ∑ j, y j ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h.col _) (sq_nonneg _)
  refine le_trans ?_ (add_le_add hx hy)
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [act, mul_sum]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun j _ => e i j

theorem lower_add (h : Lower H c) (ha : Schur A L) :
    Lower (fun i j => H i j + A i j) (c-L) := by
  intro x
  have e (i : ι) : act (fun i j => H i j + A i j) x i = act H x i + act A x i := by
    simp only [act,add_mul,sum_add_distrib]
  simp only [e,mul_add,sum_add_distrib]
  linarith [h x, bilinear ha x x, neg_le_abs (∑ i, x i * act A x i)]

theorem exp_variation {t b a d : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (ht : |t| ≤ a*d) :
    |exp t - 1| ≤ (a/b) * exp ((a+b)*d) := by
  have h₁ : |exp t - 1| ≤ |t| * exp |t| := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) (exp_pos t).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h
    apply abs_le.mpr
    constructor
    · have h' := mul_le_mul_of_nonneg_left (one_le_exp (abs_nonneg t)) (abs_nonneg t)
      linarith [add_one_le_exp t,neg_le_abs t]
    · have h' := mul_le_mul (le_abs_self t) (exp_le_exp.mpr (le_abs_self t))
        (exp_pos _).le (abs_nonneg _)
      linarith
  apply h₁.trans
  rw [add_mul, exp_add]
  have h₂ : |t| ≤ a/b * exp (b*d) := by
    exact ht.trans ((show a*d = a/b*(b*d) by field_simp).le.trans
      (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (b*d)]) (by positivity)))
  rw [mul_comm (exp (a*d)), ← mul_assoc]
  exact mul_le_mul h₂ (exp_le_exp.mpr ht) (exp_pos _).le (by positivity)

/-- D bounds the change of distance to the anchor across i,j.
Both signs in the exponential weights are allowed. -/
theorem weighted_schur {D : ι → ι → ℝ} {w : ι → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b)
    (hw : ∀ i j, |w i - w j| ≤ a * D i j)
    (h : Schur (fun i j => exp ((a+b)*D i j) * H i j) L) :
    Schur (fun i j => (exp (w i - w j) - 1)*H i j) (a/b * L) := by
  have e (i j : ι) : |(exp (w i-w j)-1)*H i j| ≤
      a/b * |exp ((a+b)*D i j) * H i j| := by
    rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (exp_variation hb ha (hw i j)) (abs_nonneg _)
  constructor
  · intro i
    apply le_trans _ (mul_le_mul_of_nonneg_left (h.row i) (by positivity : 0 ≤ a/b))
    rw [mul_sum]
    exact sum_le_sum fun j _ => e i j
  · intro j
    apply le_trans _ (mul_le_mul_of_nonneg_left (h.col j) (by positivity : 0 ≤ a/b))
    rw [mul_sum]
    exact sum_le_sum fun i _ => e i j

end KSVacuum.Cube.Matrix
