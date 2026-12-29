import KSVacuum.RectJetProduct

/-!
# A summable derivative envelope with explicit dependence on the exponential rate
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Finset
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {n r : ℕ} {C D K L : ℝ}
open Atlas
variable {U V : E → GroupQ}
open TreeChart
variable {N M T : ℕ} {W : E → Edge N M T → GroupQ}
  (h : ∀ e, Link n (fun t => W t e) D)
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow TreeChart.Series
variable {d : ℕ} (v : Energy.Lattice) (I : Slots d)
  {α β R : ℝ} {P : Coefficient d} (b : LogBound n C) (p : 0 < α)

def moment (j : ℕ) (α : ℝ) := (j.factorial / α^j : ℝ) * Real.exp α

include p in
theorem power_bound (j : ℕ) (x : ℝ) (l : 0 ≤ x) :
    (x+1)^j ≤ moment j α * Real.exp (α*x) := by
  refine (polynomial_exp p j (show 0 ≤ x+1 by positivity)).trans_eq ?_
  rw [moment,mul_add,mul_one,Real.exp_add]
  ring

def price (n d j : ℕ) (C D α : ℝ) :=
  (n.factorial*C)^d * (6*d*D)^j * moment j α

include b p in
theorem price_nonneg (l : 0 ≤ D) (j : ℕ) : 0 ≤ price n d j C D α := by
  have := b.1
  unfold price moment
  positivity

include h b p in
theorem derivative_bound (P : Coefficient d) (j : ℕ) (u : j ≤ n) (t : E) :
    ‖iteratedFDeriv ℝ j (fun t => contribution P v (W t) I) t‖ ≤
      price n d j C D α * (weight α v I * |P v I|) := by
  have l : 0 ≤ D := (h (project N M T v,0)).scale
  have k := b.1
  refine ((monomial_control h v I b).left (P v I) |>.bound j u t).trans ?_
  have q : (d:ℝ) * ((6*reach v I+1)*D) ≤ 6*d*D*((reach v I:ℝ)+1) := by
    nlinarith [show (0:ℝ) ≤ d*D by positivity]
  have a := pow_le_pow_left₀ (by positivity) q j
  rw [mul_pow (6*d*D)] at a
  refine (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left
    (power_bound p j _ (Nat.cast_nonneg _)) (by positivity))) (by positivity)).trans_eq ?_
  unfold price weight
  ring

end KSVacuum.Haar.Forest.Rect.Jets
