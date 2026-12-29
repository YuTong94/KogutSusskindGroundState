import KSVacuum.LocalJetMatrix

/-!
# Convolution with an additional retained derivative label
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {i j : I} (p : 0 < α) {F : (I → ℝ) → I → ℝ}
  (geo : G.Growth V s) (hV : 0 ≤ V)
variable {H K : (I → ℝ) → Mat I} {u v : I → ℝ}

def productCost (V α B C : ℝ) (s n : ℕ) := 2^n * B * C * price V α s

include p hV in
theorem productCost_nonneg (b : 0 ≤ B) (c : 0 ≤ C) (n : ℕ) :
    0 ≤ productCost V α B C s n := by
  have := price_nonneg hV p s
  unfold productCost
  positivity

include p in
omit [Fintype I] in
theorem retained_weight (m : 0 ≤ β) (e : β ≤ α/8) (i a j : I)
    (d : u i * v a ≤ w i * exp (β*G.d i a)) (q : 0 ≤ w i) :
    u i * v a * (attenuate G α i a * (attenuate G α a j * exp (β*G.d i a))) ≤
      w i * (attenuate G β i j * exp (-(α/2)*G.d i a)) := by
  have t := mul_nonneg (attenuate_pos G α i a).le
    (mul_nonneg (attenuate_pos G α a j).le (exp_pos (β*G.d i a)).le)
  apply (mul_le_mul_of_nonneg_right d t).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ q
  simp only [attenuate,← exp_add,exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left (G.tri i a j) m,
    mul_le_mul_of_nonneg_right (show β ≤ α/6 by linarith) (G.nonneg i a),
    mul_le_mul_of_nonneg_right (show β ≤ α by linarith) (G.nonneg a j)]

include p geo hV in
theorem retained_sum (m : 0 ≤ β) (e : β ≤ α/8) (b : 0 ≤ B) (c : 0 ≤ C)
    (i j : I) (d : ∀ a, u i * v a ≤ w i * exp (β*G.d i a)) (q : 0 ≤ w i) :
    (∑ a, 2^n * (B*u i*attenuate G α i a) *
      (C*v a*attenuate G α a j * exp (β*G.d i a))) ≤
      productCost V α B C s n * w i * attenuate G β i j := by
  have t := attenuate_pos G β i j
  have r := geo.shell hV p i
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left r
    (by positivity : 0 ≤ 2^n*B*C*w i*attenuate G β i j)) ?_)
  · rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    convert mul_le_mul_of_nonneg_left (retained_weight (G := G) p m e i a j
      (u := u) (v := v) (w := w) (d a) q)
      (by positivity : 0 ≤ 2^n*B*C) using 1 <;> ring
  unfold productCost
  exact le_of_eq (by ring)

end KSVacuum.Hessian.Coordinates
