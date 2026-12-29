import KSVacuum.MicroHeatWeight

/-!
# The finite magnetic kernel and its unrestricted free upper bound
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped Classical Quaternion
namespace KSVacuum.Physical.PW.Micro

open Haar TimeRing Quadrature.Hopf

variable {I : Type} [Fintype I] {n m N M T : ℕ} {x a c θ s : ℝ}
  {P Q : I → GroupQ} {V : (I → GroupQ) → ℝ}

def walkKernel (a c : ℝ) (V : (I → GroupQ) → ℝ) (n : ℕ) (P Q : I → GroupQ) :=
  ∫ Z, walkDensity (bridgeStep (a*c) n) P Q (weight a c V P Q) Z ∂walkLaw I (n+n+1)

variable (ha : 0 < a) (hc : 0 < c) (small : 36 * (a*c) ≤ 1)
  (n : ℕ) (P Q : I → GroupQ)
include ha hc small

theorem walkKernel_nonneg (V : (I → GroupQ) → ℝ) :
    0 ≤ walkKernel a c V n P Q := by
  have h := mul_pos ha hc
  have u := (bridgeStep_le h n).trans (by linarith only [small] : a*c ≤ 1)
  exact integral_nonneg fun Z => mul_nonneg (weight_pos _ _ _ _ _ _).le
    (prod_nonneg fun i _ => density_nonneg (bridgeStep_pos h n) u (P i) (Q i) (Z i))

theorem walkKernel_free (v : Continuous V) (p : ∀ x, 0 ≤ V x) :
    walkKernel a c V n P Q ≤ ∏ i, oneLink (a*c) (P i) (Q i) := by
  have h := mul_pos ha hc
  have w := bridgeStep_pos h n
  have u := (bridgeStep_le h n).trans (by linarith only [small] : a*c ≤ 1)
  let f := fun i (z : Paths GroupQ (n+n+1)) =>
    chainDensity (bridgeStep (a*c) n) (P i) (Q i) z
  have e : Continuous (fun Z : Walk I (n+n+1) => ∏ i, f i (Z i)) :=
    continuous_finsetProd _ fun i _ => (density_continuous w (P i) (Q i) _).comp
      (continuous_apply i)
  have b : (∫ Z, ∏ i, f i (Z i) ∂walkLaw I (n+n+1)) = ∏ i, oneLink (a*c) (P i) (Q i) := by
    rw [walkLaw,integral_fintype_prod_eq_prod (E := fun _ : I => Paths GroupQ (n+n+1)) f]
    exact prod_congr rfl fun i _ => bridge_free h (by linarith only [small]) n (P i) (Q i)
  refine le_trans ?_ b.le
  refine integral_mono (int_compact (walkDensity_continuous w
    (weight_continuous a c v P Q _) P Q)) (int_compact e) fun Z => ?_
  exact mul_le_of_le_one_left (prod_nonneg fun i _ =>
    density_nonneg w u (P i) (Q i) (Z i)) (weight_le_one ha hc.le p P Q Z)

end KSVacuum.Physical.PW.Micro
