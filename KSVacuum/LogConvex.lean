import KSVacuum.TracePower
import KSVacuum.Doubling
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Log convexity of even trace powers under a symmetric flow

This proof differentiates matrices only. No differentiable choice of
eigenvectors, simplicity assumption or complex interpolation is needed.
-/

noncomputable section
open Matrix Real
open scoped Matrix.Norms.Operator
namespace KSVacuum.TracePower
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_differential (n : ℕ) (H D : Mat ι) :
    trace (differential n H D) = n * trace (D * H^n.pred) := by
  rw [differential, trace_sum]
  have e (k : ℕ) (hk : k ∈ Finset.range n) :
      trace (H^(n.pred-k) * D * H^k) = trace (D * H^n.pred) := by
    have hk' := Finset.mem_range.mp hk
    rw [trace_mul_cycle, ← pow_add, Nat.add_sub_of_le (by rw [Nat.pred_eq_sub_one]; omega), trace_mul_comm]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem trace_flow (n : ℕ) (H C : Mat ι) :
    trace (differential n H (C*H + H*C)) = 2*n * trace (C * H^n) := by
  rw [trace_differential]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.pred_succ, add_mul, trace_add, mul_assoc C H, ← pow_succ',
      mul_assoc H C, trace_mul_comm H, mul_assoc, ← pow_succ]
    ring

omit [DecidableEq ι] in
theorem deriv_trace {H : ℝ → Mat ι} {D : Mat ι} {s : ℝ} (h : HasDerivAt H D s) :
    HasDerivAt (fun t => trace (H t)) (trace D) s :=
  (traceLinearMap ι ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h

theorem deriv_trace_pow {H : ℝ → Mat ι} {D : Mat ι} {s : ℝ} (h : HasDerivAt H D s) (n : ℕ) :
    HasDerivAt (fun t => trace (H t ^ n)) (n * trace (D * H s ^ n.pred)) s := by
  rw [← trace_differential]
  exact deriv_trace (h.fun_pow' n)

theorem deriv_trace_flow {H : ℝ → Mat ι} {C : Mat ι} {s : ℝ}
    (h : HasDerivAt H (C * H s + H s * C) s) (n : ℕ) :
    HasDerivAt (fun t => trace (H t ^ n)) (2*n * trace (C * H s^n)) s := by
  rw [← trace_flow]
  exact deriv_trace (h.fun_pow' n)

/-- The scalar criterion is also useful after a finite-dimensional
approximation to a ring integral. -/
theorem log_convex_of_derivatives {D : Set ℝ} (hd : Convex ℝ D)
    {F G K : ℝ → ℝ} (hp : ∀ x ∈ D, 0 < F x)
    (hf : ∀ x ∈ D, HasDerivAt F (G x) x)
    (hg : ∀ x ∈ D, HasDerivAt G (K x) x)
    (hc : ∀ x ∈ D, G x ^ 2 ≤ F x * K x) :
    ConvexOn ℝ D (fun x => log (F x)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg hd
    (f' := G/F) (f'' := fun x => (K x * F x - G x * G x) / F x ^ 2) ?_ ?_ ?_ ?_
  · exact fun x hx => ((hf x hx).log (hp x hx).ne').continuousAt.continuousWithinAt
  · exact fun x hx => ((hf x (interior_subset hx)).log
      (hp x (interior_subset hx)).ne').hasDerivWithinAt
  · intro x hx
    have h := interior_subset hx
    exact ((hg x h).div (hf x h) (hp x h).ne').hasDerivWithinAt
  · intro x hx
    apply div_nonneg _ (sq_nonneg _)
    linarith [hc x (interior_subset hx)]

theorem log_convex {D : Set ℝ} (hd : Convex ℝ D) {H : ℝ → Mat ι} {C : Mat ι}
    (hc : C.IsHermitian) (hh : ∀ s ∈ D, (H s).IsHermitian)
    (h : ∀ s ∈ D, HasDerivAt H (C * H s + H s * C) s) (l : ℕ)
    (hp : ∀ s ∈ D, 0 < trace (H s ^ (2*l))) :
    ConvexOn ℝ D (fun s => log (trace (H s ^ (2*l)))) := by
  let n := 2*l
  refine log_convex_of_derivatives hd (G := fun s => 2*n * trace (C * H s^n))
    (K := fun s => 2*n * response n (H s) C) hp
    (fun s hs => deriv_trace_flow (h s hs) n) ?_ ?_
  · intro s hs
    exact (deriv_trace (((h s hs).fun_pow' n).const_mul C)).const_mul (2*(n:ℝ))
  · intro s hs
    have e := spectral_inequality l (hh s hs) hc
    have k := mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ 2*n)
    dsimp only [n] at k ⊢
    linarith only [k]

end KSVacuum.TracePower
