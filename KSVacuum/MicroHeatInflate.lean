import KSVacuum.MicroHeatConvolution
import KSVacuum.MicroHeatTail

/-!
# Gaussian absorption for the product kernel in every link coordinate
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {I : Type} [Fintype I]

def inflation (I : Type) [Fintype I] := (216*upperRatio) ^ Fintype.card I

def displacement (P Q : LinkField I) := ∑ i, geodesic (P i) (Q i)

theorem inflation_pos : 0 < inflation I :=
  pow_pos (mul_pos (by norm_num) upperRatio_pos) _

theorem displacement_nonneg (P Q : LinkField I) : 0 ≤ displacement P Q :=
  sum_nonneg fun _ _ => (geodesic_bounds _ _).1

theorem displacement_comm (P Q : LinkField I) : displacement P Q = displacement Q P :=
  sum_congr rfl fun _ _ => geodesic_comm _ _

variable {t : ℝ} (ht : 0 < t) (u : 36*t ≤ 1)
include ht

theorem scalar_moment (d : ℝ) : d ≤ 8 * √t * exp ((1/8)*d^2/t) := by
  have q : d / √t ≤ 8 * exp ((1/8)*d^2/t) := by
    have e (x : ℝ) : x ≤ 8 * exp ((1/8)*x^2) := by
      linarith only [add_one_le_exp ((1/8)*x^2),sq_nonneg (x-1/2)]
    have b : (d/√t)^2 = d^2/t := by rw [div_pow,sq_sqrt ht.le]
    rw [mul_div_assoc,← b]
    exact e _
  exact ((div_le_iff₀ (sqrt_pos.mpr ht)).mp q).trans_eq (by ring)

include u

theorem inflate_link (p q : GroupQ) :
    exp ((1/8)*geodesic p q^2/t) * oneLink t p q ≤ 216*upperRatio * oneLink (36*t) p q := by
  have b := enlarged ht le_rfl u (geodesic_bounds p q).1 p q le_rfl
  refine (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans_eq ?_
  rw [endpointCost,← mul_assoc,mul_left_comm _ (216*upperRatio),
    ← exp_add,show (1/8)*geodesic p q^2/t + -(1/8)*geodesic p q^2/t = 0 by ring,
    exp_zero,mul_one]

theorem inflate_product (P Q : LinkField I) :
    exp (∑ i, (1/8)*geodesic (P i) (Q i)^2/t) * freeDensity t P Q ≤
      inflation I * freeDensity (36*t) P Q := by
  have w : t ≤ 1 := by linarith
  rw [exp_sum,freeDensity,← prod_mul_distrib]
  refine (prod_le_prod₀ (fun i _ =>
    mul_nonneg (exp_pos _).le (oneLink_pos ht w (P i) (Q i)).le)
    (fun i _ => inflate_link ht u (P i) (Q i))).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ]
  rfl

theorem inflate_plain (P Q : LinkField I) :
    freeDensity t P Q ≤ inflation I * freeDensity (36*t) P Q := by
  apply le_trans _ (inflate_product ht u P Q)
  exact le_mul_of_one_le_left (free_pos ht (by linarith) P Q).le
    (one_le_exp (sum_nonneg fun _ _ => by positivity))

theorem inflate_moment (P Q : LinkField I) :
    displacement P Q * freeDensity t P Q ≤
      ((Fintype.card I : ℝ) * (8*√t)) * (inflation I * freeDensity (36*t) P Q) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (inflate_product ht u P Q) (by positivity :
    0 ≤ (Fintype.card I:ℝ) * (8*√t)))
  rw [← mul_assoc,mul_assoc (Fintype.card I:ℝ),← nsmul_eq_mul,← card_univ,← sum_const]
  apply mul_le_mul_of_nonneg_right _ (free_pos ht (by linarith) P Q).le
  exact sum_le_sum fun i _ => (scalar_moment ht _).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (single_le_sum (f := fun i => (1/8)*geodesic (P i) (Q i)^2/t)
      (fun _ _ => by positivity) (mem_univ i))) (by positivity))

end KSVacuum.Physical.PW.Micro
