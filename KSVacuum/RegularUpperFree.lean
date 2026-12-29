import KSVacuum.RegularUpperWalk

/-!
# Gaussian decay in all endpoint chordal distances at once
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped Classical Quaternion
namespace KSVacuum.Physical.PW.Micro

open Haar TimeRing Quadrature.Hopf

variable {I : Type} [Fintype I] {n m N M T : ℕ} {x a c θ s : ℝ}
  {P Q : I → GroupQ} {V : (I → GroupQ) → ℝ}

variable (ha : 0 < a) (hc : 0 < c) (small : 36 * (a*c) ≤ 1)
  (n : ℕ) (P Q : I → GroupQ)
include ha hc small

theorem walkKernel_time (v : Continuous V) (p : ∀ x, 0 ≤ V x) :
    walkKernel a c V n P Q ≤
      exp (-((∑ i, dist (P i) (Q i)^2) / (a*c))) *
      (upperRatio * heatScale (a*c)) ^ Fintype.card I := by
  have ht := mul_pos ha hc
  have hl : a*c ≤ 1 := by linarith only [small]
  have r := upperRatio_pos
  have w := heatScale_pos ht
  have h (i : I) :
      oneLink (a*c) (P i) (Q i) ≤
        exp (-(dist (P i) (Q i)^2 / (a*c))) * (upperRatio * heatScale (a*c)) := by
    refine (oneLink_bounds ht hl _ _).2.trans ?_
    rw [mul_comm (upperRatio * _),← neg_div (a*c)]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (div_le_div_of_nonneg_right ?_ ht.le)) (by positivity)
    have e := pow_le_pow_left₀ (mul_nonneg zero_le_two dist_nonneg)
      (geodesic_chord (P i) (Q i)).1 2
    linarith only [e]
  refine (walkKernel_free ha hc small n P Q v p).trans ?_
  simp only [Finset.sum_div,← Finset.sum_neg_distrib,exp_sum,← card_univ,
    ← prod_const,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => (oneLink_pos ht hl _ _).le) (fun i _ => h i)

end KSVacuum.Physical.PW.Micro
