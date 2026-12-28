import KSVacuum.RowRank

/-!
# Trace of the square root by testing another basis

On a unit vector the average of the frequencies is bounded by their
root mean square. The sum of the averages over any orthonormal basis
is the sum of all frequencies.
-/

noncomputable section
open Finset
namespace KSVacuum.Oscillator
variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Fintype κ]

theorem parseval (b : OrthonormalBasis ι ℝ E) (x : E) :
    (∑ j, inner ℝ x (b j) ^ 2) = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner x x]
  exact sum_congr rfl fun i _ => by rw [sq,real_inner_comm (b i) x]

def averageFreq (b : OrthonormalBasis ι ℝ E) (w : ι → ℝ) (x : E) :=
  ∑ j, w j * inner ℝ x (b j)^2

theorem trace_freq (b : OrthonormalBasis ι ℝ E) (v : OrthonormalBasis κ ℝ E)
    (w : ι → ℝ) :
    (∑ i, averageFreq b w (v i)) = ∑ j, w j := by
  unfold averageFreq
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  simp_rw [real_inner_comm (b j) _]
  rw [parseval,b.orthonormal.norm_eq_one,one_pow,mul_one]

theorem rms_bound (b : OrthonormalBasis ι ℝ E) (w : ι → ℝ) {x : E} (hx : ‖x‖ = 1) :
    averageFreq b w x ^ 2 ≤ ∑ j, (w j)^2 * inner ℝ x (b j)^2 := by
  have e := univ.sum_mul_sq_le_sq_mul_sq (fun j => w j * inner ℝ x (b j))
    (fun j => inner ℝ x (b j))
  simp only [mul_pow,parseval,hx,one_pow,mul_one] at e
  simpa only [averageFreq, sq, mul_assoc] using e

/-- Use unit trial frequency on the low modes. -/
theorem shifted_rms {z a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (h : z^2 ≤ a^2 + p) :
    z ≤ a + p/2 + if a < 1 then 1 else 0 := by
  split
  next he => nlinarith [sq_nonneg (z-1)]
  next he => nlinarith [sq_nonneg (z-a), mul_nonneg (sub_nonneg.mpr (not_lt.mp he)) hp]

end KSVacuum.Oscillator
