import KSVacuum.VarianceRootLocalized
import KSVacuum.VarianceCostFinite

/-!
# Summing spatially attenuated mixed derivative costs
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}
variable {I : Type} [Fintype I] {x : I → ℝ} {T : E → (I → ℝ) → ℝ}
variable {G : Hessian.Grid I} {α β V R : ℝ} {d : ℕ}
  {a b : E × (I → ℝ)} {i j : I} (geo : G.Growth V d) (v₀ : 0 ≤ V) (p₀ : 0 < α)
  (hr : 0 < R) (l : b ∈ closedBall a (R/2)) (m : 0 ≤ B)

variable {J : Type} [Fintype J] {ρ : J → I} (o : Occupancy ρ D) (m₀ : 0 ≤ D)
  (h : ∀ n, 0 ≤ K n) (u₀ : ∀ n, 0 ≤ L n)

def shellPrice (V α : ℝ) (d n : ℕ) := price V (2 * interpolatedRate α n) d

def collectedPrice (V α D : ℝ) (d : ℕ) (K : ℕ → ℝ) (n : ℕ) :=
  K n * (D * shellPrice V α d n)

def pairedPrice (V α : ℝ) (d : ℕ) (K L : ℕ → ℝ) (n : ℕ) :=
  mixedProduct K L n * shellPrice V α d n

def tracedPrice (V α : ℝ) (d : ℕ) (K : ℕ → ℝ) (n : ℕ) :=
  K (n+1) * shellPrice V α d (n+1)

include h u₀ in
theorem mixed_nonneg (n : ℕ) : 0 ≤ mixedProduct K L n :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by positivity) (h _)) (u₀ _)

include p₀

theorem rate_decreases (e : r ≤ n) : interpolatedRate α n ≤ interpolatedRate α r :=
  div_le_div_of_nonneg_left p₀.le (by positivity) (pow_le_pow_right₀ (by norm_num) e)

include h u₀ in
omit [Fintype I] in
theorem paired_weight (G : Hessian.Grid I) (i j : I) (n : ℕ) :
    mixedProduct (weightedCost G α K i j) L n ≤ weightedCost G α (mixedProduct K L) i j n := by
  simp only [mixedProduct,weightedCost,sum_mul]
  refine sum_le_sum fun r hr => ?_
  have q := attenuate_mono G (rate_decreases p₀ (Nat.le_of_lt_succ (mem_range.mp hr))) i j
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left q (h r)) (by positivity)) (u₀ (n-r))).trans_eq (by ring)

include v₀

theorem shell_nonneg (d n : ℕ) : 0 ≤ shellPrice V α d n :=
  price_nonneg v₀ (mul_pos (by norm_num) (rate_positive p₀ n)) d

include m₀ h in
theorem collected_nonneg (d n : ℕ) : 0 ≤ collectedPrice V α D d K n :=
  mul_nonneg (h n) (mul_nonneg m₀ (shell_nonneg v₀ p₀ d n))

include geo h

theorem weighted_shell (i : I) (n : ℕ) :
    ∑ j, weightedCost G α K i j n ≤ K n * shellPrice V α d n := by
  simp only [weightedCost,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (h n)
  have w := geo.shell v₀ (mul_pos (by norm_num : (0:ℝ) < 2) (rate_positive p₀ n)) i
  simp only [attenuate]
  rwa [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at w

include o m₀ in
theorem collected_shell (i : I) (n : ℕ) :
    ∑ j, weightedCost G α K (ρ j) i n ≤ collectedPrice V α D d K n := by
  simp only [weightedCost,collectedPrice,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (h n)
  have w := o.shell geo v₀ (mul_pos (by norm_num : (0:ℝ) < 2) (rate_positive p₀ n)) m₀ i
  simp only [attenuate,G.flip _ i]
  rwa [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at w

include u₀ in
theorem paired_shell (i : I) (n : ℕ) :
    ∑ j, mixedProduct (weightedCost G α K i j) L n ≤ pairedPrice V α d K L n :=
  (sum_le_sum (fun j _ => paired_weight p₀ h u₀ G i j n)).trans
    (weighted_shell geo v₀ p₀ (mixed_nonneg h u₀) i n)

end KSVacuum.Perturbed.Variance.Roots
