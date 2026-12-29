import KSVacuum.LocalJetRule

/-!
# A summable intermediate coordinate in the chain rule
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

def composeRate (α : ℝ) : ℕ → ℝ
  | 0 => α
  | n+1 => min (α/8) (composeRate (α/2) n)

def composeCost (V α C : ℝ) (s : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + 2^n*composeCost V (α/2) C s n*C*price V (α/2) s

include p in
theorem compose_rate (n : ℕ) : 0 < composeRate α n ∧ composeRate α n ≤ α := by
  induction n generalizing α with
  | zero => exact ⟨p,le_rfl⟩
  | succ n ih =>
    rw [composeRate]
    exact ⟨lt_min (by positivity) (ih (half_pos p)).1,(min_le_left ..).trans (by linarith)⟩

include hV p in
theorem compose_cost (c : 0 ≤ C) (n : ℕ) : 1 ≤ composeCost V α C s n := by
  induction n generalizing α with
  | zero => exact le_rfl
  | succ n ih =>
    rw [composeCost]
    have q := zero_le_one.trans (ih (half_pos p))
    have e := price_nonneg hV (half_pos p) s
    exact le_add_of_nonneg_right (by positivity)

omit [Fintype I] in
include p in
theorem joined_decay (m : 0 ≤ β) (u : β ≤ α/8) (i a j : I) :
    attenuate G (α/2) i a * (attenuate G (α/2) a j * exp (β*G.d i a)) ≤
      attenuate G β i j * exp (-(α/2/2)*G.d i a) := by
  simp only [attenuate,← exp_add,exp_le_exp]
  have z := mul_le_mul_of_nonneg_left (G.tri i a j) m
  nlinarith only [z,mul_le_mul_of_nonneg_right u (G.nonneg i a),
    mul_le_mul_of_nonneg_right (show β ≤ α/2 by linarith) (G.nonneg a j)]

include geo hV p in
theorem composition_sum (m : 0 ≤ β) (u : β ≤ α/8)
    (b : 0 ≤ B) (c : 0 ≤ C) (l : 0 ≤ A) (n : ℕ) (i j : I) :
    (∑ a, 2^n*(A*(B*attenuate G (α/2) i a))*
      (C*attenuate G (α/2) a j * exp (β*G.d i a))) ≤
        (1+2^n*A*C*price V (α/2) s)*B*attenuate G β i j := by
  have t := attenuate_pos G β i j
  have g := geo.shell hV (half_pos p) i
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left g
    (by positivity : 0 ≤ 2^n*A*C*B*attenuate G β i j)) ?_)
  · rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    convert mul_le_mul_of_nonneg_left (joined_decay (G := G) p m u i a j)
      (by positivity : 0 ≤ 2^n*A*C*B) using 1 <;> ring
  nlinarith only [mul_nonneg b t.le]

end KSVacuum.Hessian.Coordinates
