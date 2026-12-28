import KSVacuum.Schur
import Mathlib.Analysis.Real.Sqrt

/-!
# Coordinate estimates for the linearized stationary equation

The bound is phrased for arbitrary solutions. It applies directly to
differences of minimizers with H the averaged Hessian on their segment.
No determinant estimate is needed.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Cube.Matrix
variable {ι : Type*} [Fintype ι] {H : ι → ι → ℝ} {c L : ℝ} {w : ι → ℝ}

theorem lower_square (hc : 0 ≤ c) (h : Lower H c) (x : ι → ℝ) :
    c^2 * ∑ i, x i ^ 2 ≤ ∑ i, act H x i ^ 2 := by
  have e := h x
  have hx : 0 ≤ ∑ i, x i ^ 2 := by positivity
  rcases hx.eq_or_lt with h₀ | hp
  · rw [← h₀, mul_zero]
    positivity
  have h' := (pow_le_pow_left₀ (mul_nonneg hc hx) e 2).trans
    (univ.sum_mul_sq_le_sq_mul_sq x (act H x))
  rw [mul_pow, sq (∑ i, x i^2), ← mul_assoc, mul_comm (∑ i, x i^2) (∑ i, act H x i ^ 2)] at h'
  exact le_of_mul_le_mul_right h' hp

def conjugate (H : ι → ι → ℝ) (w : ι → ℝ) (i j : ι) :=
  exp (w i - w j) * H i j

theorem act_conjugate (x : ι → ℝ) (i : ι) :
    act (conjugate H w) (fun j => exp (w j)*x j) i = exp (w i) * act H x i := by
  unfold act
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjugate,exp_sub]
  field_simp

theorem weighted_lower (h : Lower H c)
    (he : Schur (fun i j => (exp (w i - w j) - 1) * H i j) L)
    (hl : L ≤ c/2) : Lower (conjugate H w) (c/2) := by
  have e := lower_add h he
  have k : (fun i j => H i j + (exp (w i-w j)-1)*H i j) = conjugate H w := by
    ext i j
    unfold conjugate
    ring
  rw [k] at e
  intro x
  exact (mul_le_mul_of_nonneg_right (by linarith : c/2 ≤ c-L) (by positivity)).trans (e x)

theorem center_square (i : ι) (hw : w i = 0) (hc : 0 < c)
    (h : Lower (conjugate H w) (c/2)) (x : ι → ℝ) :
    (c/2)^2 * x i ^ 2 ≤ ∑ j, (exp (w j)*act H x j)^2 := by
  have e := lower_square (half_pos hc).le h (fun j => exp (w j)*x j)
  simp_rw [act_conjugate] at e
  apply le_trans _ e
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have f := single_le_sum (f := fun j => (exp (w j)*x j)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  rwa [hw, exp_zero, one_mul] at f

/-- If the forcing is uniformly small in the weighted norm, the response
at the anchor is small, independently of dimension. -/
theorem response (i : ι) (hw : w i = 0) (hc : 0 < c)
    (h : Lower (conjugate H w) (c/2)) {x : ι → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (he : ∑ j, (exp (w j)*act H x j)^2 ≤ M^2) :
    |x i| ≤ 2*M/c := by
  have e := (center_square i hw hc h x).trans he
  have h' : c/2 * |x i| ≤ M := by
    apply le_of_sq_le_sq _ hm
    rw [mul_pow, sq_abs]
    exact e
  rw [le_div_iff₀ hc]
  linarith

theorem bounded_forcing (i : ι) (hw : w i = 0) (hc : 0 < c)
    (h : Lower (conjugate H w) (c/2)) {x : ι → ℝ} {M R : ℝ}
    (hm : 0 ≤ M) (hr : 0 ≤ R) (he : ∀ j, |act H x j| ≤ M)
    (hv : ∑ j, exp (w j)^2 ≤ R^2) :
    |x i| ≤ 2*(R*M)/c := by
  apply response i hw hc h (by positivity)
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [mul_pow, ← sq_abs (act H x j)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (he j) _) (sq_nonneg _)

/-- Forcing supported far away gives exponential, rather than
volume-dependent, sensitivity. -/
theorem local_forcing (i : ι) (hw : w i = 0) (hc : 0 < c)
    (h : Lower (conjugate H w) (c/2)) {x : ι → ℝ} {M R D : ℝ}
    (hm : 0 ≤ M) (hr : 0 ≤ R)
    (he : ∀ j, |act H x j| ≤ M * exp (-max 0 (D + w j/2)))
    (hv : ∑ j, exp (w j/2)^2 ≤ R^2) :
    |x i| ≤ 2*(R*(M*exp (-D)))/c := by
  apply response i hw hc h (by positivity)
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [← mul_pow, ← sq_abs (exp _ * _), abs_mul, abs_of_pos (exp_pos _)]
  apply pow_le_pow_left₀ (by positivity)
  apply (mul_le_mul_of_nonneg_left (he j) (exp_pos _).le).trans
  rw [mul_left_comm, mul_left_comm (exp (w j/2)), ← exp_add, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [le_max_right 0 (D + w j/2)])) hm

end KSVacuum.Cube.Matrix
