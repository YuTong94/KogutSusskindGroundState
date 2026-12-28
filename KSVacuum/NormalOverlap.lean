import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Hellinger affinity of shifted real normal densities
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
namespace KSVacuum.Initialization

def affinity (a b : ℝ) (v : ℝ≥0) := exp (-(a-b)^2 / (8*v))

theorem normal_overlap (a b : ℝ) (v : ℝ≥0) (x : ℝ) :
    √(gaussianPDFReal a v x) * √(gaussianPDFReal b v x) =
      affinity a b v * gaussianPDFReal ((a+b)/2) v x := by
  rw [← Real.sqrt_mul (gaussianPDFReal_nonneg _ _ _)]
  apply (Real.sqrt_eq_iff_eq_sq (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
    (gaussianPDFReal_nonneg _ _ _)) (mul_nonneg (exp_pos _).le
      (gaussianPDFReal_nonneg _ _ _))).mpr
  unfold gaussianPDFReal
  rw [mul_mul_mul_comm,← exp_add,mul_pow,mul_pow,← exp_natCast_mul,← exp_natCast_mul]
  rw [mul_left_comm,← exp_add,← sq]
  congr 2
  push_cast
  ring

private theorem mean_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (t : ℝ) :
    t * |p-q| ≤ p+q-2*√p*√q+t^2/2*(p+q) := by
  have p2 := Real.sq_sqrt hp
  have q2 := Real.sq_sqrt hq
  have s : (√p+√q)^2 ≤ 2*(p+q) := by nlinarith [sq_nonneg (√p-√q)]
  have z := mul_le_mul_of_nonneg_left s (sq_nonneg t)
  cases le_total q p with
  | inl e =>
    rw [abs_of_nonneg (sub_nonneg.mpr e)]
    nlinarith only [p2,q2,z, sq_nonneg (2*(√p-√q)-t*(√p+√q)),
      congrArg (fun r => t*r) p2,congrArg (fun r => t*r) q2]
  | inr e =>
    rw [abs_of_nonpos (sub_nonpos.mpr e)]
    nlinarith only [p2,q2,z, sq_nonneg (2*(√q-√p)-t*(√p+√q)),
      congrArg (fun r => t*r) p2,congrArg (fun r => t*r) q2]

theorem normal_mean_bound (a b : ℝ) (v : ℝ≥0) (t x : ℝ) :
    t * |gaussianPDFReal a v x - gaussianPDFReal b v x| ≤
    (1+t^2/2)*(gaussianPDFReal a v x + gaussianPDFReal b v x)
      - 2*affinity a b v * gaussianPDFReal ((a+b)/2) v x := by
  apply (mean_bound (gaussianPDFReal_nonneg a v x) (gaussianPDFReal_nonneg b v x) t).trans_eq
  rw [mul_assoc 2,normal_overlap]
  ring

end KSVacuum.Initialization
