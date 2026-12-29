import KSVacuum.MicroHeatBridgeProduct

/-!
# Finite Jensen bound for retaining a fraction of the spatial action
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped Classical Quaternion
namespace KSVacuum.Physical.PW.Micro

open Haar TimeRing Quadrature.Hopf

variable {I : Type} [Fintype I] {n m N M T : ℕ} {x a c θ s : ℝ}
  {P Q : I → GroupQ} {V : (I → GroupQ) → ℝ}

/-- The exponential of a mean is bounded by the mean of the exponentials. -/
theorem exp_average (f : Fin m → ℝ) (u : m * x ≤ ∑ i, f i) :
    m * exp x ≤ ∑ i, exp (f i) := by
  have e : (m:ℝ) ≤ ∑ i, (f i - x + 1) := by
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one]
    exact le_add_of_nonneg_left (sub_nonneg.mpr u)
  refine (mul_le_mul_of_nonneg_right e (exp_pos x).le).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right
    (add_one_le_exp (f i - x)) (exp_pos x).le).trans_eq ?_
  rw [← exp_add,sub_add_cancel]

theorem exp_weight_average (p : 0 < a) (q : 0 < c) (h : 4*θ ≤ c) (d : 0 < m)
    (f : Fin m → ℝ) (b : ∀ i, 0 ≤ f i) (w : 0 ≤ x) :
    m * exp (-(c/(a*((m:ℝ)+1))) * (x + ∑ i, f i)) ≤
      ∑ i, exp (-(2*θ/a) * f i) := by
  have t : (1:ℝ) ≤ m := by exact_mod_cast d
  have u : 2*θ/a ≤ m * (c / (a * ((m:ℝ)+1))) := by
    field_simp
    nlinarith only [q,t,h,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t),
      mul_nonneg q.le (sub_nonneg.mpr t)]
  apply exp_average (fun i => -(2*θ/a) * f i)
  rw [← mul_sum,← mul_assoc,mul_neg,neg_mul,neg_mul,neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_right u (sum_nonneg fun i _ => b i)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left w) (by positivity))

end KSVacuum.Physical.PW.Micro
