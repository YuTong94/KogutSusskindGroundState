import KSVacuum.RegularUpperWalk
import KSVacuum.RegularUpperJensen

/-!
# Uniform passage from every one-slice estimate to the full bridge weight
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped Classical Quaternion
namespace KSVacuum.Physical.PW.Micro

open Haar TimeRing Quadrature.Hopf

variable {I : Type} [Fintype I] {n m N M T : ℕ} {x a c θ s : ℝ}
  {P Q : I → GroupQ} {V : (I → GroupQ) → ℝ}

variable (ha : 0 < a) (hc : 0 < c) (small : 36 * (a*c) ≤ 1)
  (h : 4*θ ≤ c) (n : ℕ) (P Q : I → GroupQ)
  (v : Continuous V) (p : ∀ x, 0 ≤ V x)
include ha hc small h p

theorem walkDensity_average (Z : Walk I (n+n+1)) :
    ((n+n+1 : ℕ) : ℝ) * walkDensity (bridgeStep (a*c) n) P Q (weight a c V P Q) Z ≤
      ∑ j, walkDensity (bridgeStep (a*c) n) P Q (sliceWeight a θ V j) Z := by
  have e := mul_pos ha hc
  have u := (bridgeStep_le e n).trans (by linarith only [small] : a*c ≤ 1)
  simp only [walkDensity,← sum_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ =>
    density_nonneg (bridgeStep_pos e n) u (P i) (Q i) (Z i))
  exact exp_weight_average ha hc h (Nat.succ_pos (n+n))
    (fun j => V (fun i => Z i j)) (fun _ => p _) (div_nonneg (add_nonneg (p P) (p Q)) zero_le_two)

include v in
theorem walkKernel_slices {B : ℝ}
    (b : ∀ j : Fin (n+n+1),
      (∫ Z, walkDensity (bridgeStep (a*c) n) P Q (sliceWeight a θ V j) Z
        ∂walkLaw I (n+n+1)) ≤ B) : walkKernel a c V n P Q ≤ B := by
  have e := bridgeStep_pos (mul_pos ha hc) n
  have g (j : Fin (n+n+1)) :
      Integrable (walkDensity (bridgeStep (a*c) n) P Q (sliceWeight a θ V j))
        (walkLaw I (n+n+1)) :=
    int_compact (walkDensity_continuous e (sliceWeight_continuous a θ v j) P Q)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((n+n+1 : ℕ) : ℝ) by positivity)
  rw [walkKernel,← integral_const_mul]
  refine (integral_mono ((int_compact (walkDensity_continuous e
    (weight_continuous a c v P Q _) P Q)).const_mul _)
    (integrable_finsetSum _ fun j _ => g j)
    (walkDensity_average ha hc small h n P Q p)).trans ?_
  rw [integral_finsetSum _ fun j _ => g j]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun j _ => b j)

end KSVacuum.Physical.PW.Micro
