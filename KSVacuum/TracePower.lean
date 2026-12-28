import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A real-variable trace inequality for the interlaced kernel

For a symmetric matrix path with H' = CH + HC, differentiate tr(Hⁿ)
twice. The off-diagonal contributions to the second derivative are
nonnegative for even powers, even when H is indefinite. A weighted
Cauchy inequality on the diagonal entries supplies log convexity.
-/

noncomputable section
open Matrix
namespace KSVacuum.TracePower

def pair (n : ℕ) (x y : ℝ) :=
  (x+y) * ∑ i ∈ Finset.range n, x^i * y^(n-1-i)

theorem pair_diag (n : ℕ) (x : ℝ) : pair n x x = 2*n*x^n := by
  rw [pair, geom_sum₂_self]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

theorem pair_nonneg (l : ℕ) (x y : ℝ) : 0 ≤ pair (2*l) x y := by
  by_cases e : x = y
  · rw [e, pair_diag, pow_mul]
    positivity
  have a : 0 ≤ (x^2-y^2)*((x^2)^l - (y^2)^l) := by
    rcases le_total (x^2) (y^2) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (pow_le_pow_left₀ (sq_nonneg _) h _))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ (sq_nonneg _) h _))
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero (sub_ne_zero.mpr e))
  rw [pair, sq (x-y), ← mul_assoc, mul_assoc (x+y), geom_sum₂_mul, pow_mul, pow_mul]
  linarith only [a]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℝ

def differential (n : ℕ) (H D : Mat ι) :=
  ∑ k ∈ Finset.range n, H^(n.pred-k) * D * H^k

def response (n : ℕ) (H C : Mat ι) :=
  trace (C * differential n H (C*H + H*C))

theorem response_diagonal (n : ℕ) (x : ι → ℝ) {C : Mat ι} (hc : C.IsHermitian) :
    response n (diagonal x) C =
      ∑ i, ∑ j, C i j ^ 2 * pair n (x i) (x j) := by
  have cs (i j : ι) : C j i = C i j := hc.apply i j
  rw [response, trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [differential, Matrix.sum_apply, diagonal_pow, mul_diagonal, diagonal_mul,
    Matrix.add_apply, Pi.pow_apply, cs i j, pair, Finset.mul_sum, Nat.pred_eq_sub_one]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem response_lower (l : ℕ) (x : ι → ℝ) {C : Mat ι} (hc : C.IsHermitian) :
    2*((2*l:ℕ):ℝ) * (∑ i, C i i ^ 2 * x i ^ (2*l)) ≤ response (2*l) (diagonal x) C := by
  rw [response_diagonal _ _ hc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ (Finset.single_le_sum (f := fun j => C i j ^ 2 * pair (2*l) (x i) (x j))
    (fun j _ => mul_nonneg (sq_nonneg _) (pair_nonneg l _ _)) (Finset.mem_univ i))
  rw [pair_diag]
  exact le_of_eq (by ring)

theorem diagonal_inequality (l : ℕ) (x : ι → ℝ) {C : Mat ι} (hc : C.IsHermitian) :
    2*((2*l:ℕ):ℝ) * (trace (C * (diagonal x)^(2*l)))^2 ≤
    trace ((diagonal x)^(2*l)) * response (2*l) (diagonal x) C := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => x i ^ l)
    (fun i => C i i * x i ^ l)
  have eq (i : ι) : x i ^ l * (C i i * x i ^ l) = C i i * x i ^ (2*l) := by
    rw [mul_comm 2 l, pow_mul]
    ring
  have sq' (i : ι) : (x i ^ l)^2 = x i ^ (2*l) := by rw [mul_comm 2 l, pow_mul]
  simp only [eq, mul_pow, sq'] at h
  have hs : 0 ≤ ∑ i, x i ^ (2*l) := by
    rw [← show (fun i => (x i ^ l)^2) = fun i => x i ^ (2*l) from funext sq']
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [diagonal_pow, trace_diagonal]
  simp only [trace, diag_apply, mul_diagonal, Pi.pow_apply]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*((2*l:ℕ):ℝ))).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (response_lower l x hc) hs

theorem trace_conjugate (u : unitary (Mat ι)) (H : Mat ι) :
    trace (Unitary.conjStarAlgAut ℝ _ u H) = trace H := by
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

theorem spectral_inequality (l : ℕ) {H C : Mat ι} (hh : H.IsHermitian) (hc : C.IsHermitian) :
    2*((2*l:ℕ):ℝ) * (trace (C * H^(2*l)))^2 ≤
    trace (H^(2*l)) * response (2*l) H C := by
  let u := star hh.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ _ u
  have eq : F H = diagonal (RCLike.ofReal ∘ hh.eigenvalues) :=
    hh.conjStarAlgAut_star_eigenvectorUnitary
  have hc' : (F C).IsHermitian := by
    change star (F C) = F C
    rw [← map_star, show star C = C from hc.eq]
  have h := diagonal_inequality l (RCLike.ofReal ∘ hh.eigenvalues) hc'
  rw [← eq] at h
  simp only [response, differential] at h ⊢
  have te (A : Mat ι) : trace A = trace (F A) := (trace_conjugate u A).symm
  rw [te (C * H^(2*l)), te (H^(2*l)), te (C * ∑ k ∈ Finset.range (2*l),
    H^((2*l).pred-k) * (C*H + H*C) * H^k)]
  simp only [map_mul, map_add, map_pow, map_sum]
  exact h

end KSVacuum.TracePower
