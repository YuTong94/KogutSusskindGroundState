import KSVacuum.RegularUpperHolderProduct
import KSVacuum.RegularUpperHolderStrip

/-!
# Finite trace Hölder by interpolation one factor at a time
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace Schatten
variable {I : Type} [Fintype I] [DecidableEq I]

variable {n : ℕ}

/-- Full noncommutative trace estimate on the simplex of reciprocal
exponents. The free contraction absorbs boundary factors of exponent zero. -/
theorem chain_trace (f : Fin n → Curve I) (v : Fin n → ℂ)
    (p : ∀ i, 0 ≤ (v i).re) (s : (∑ i, (v i).re) = 1)
    (A : Mat I) (g : ‖A‖ ≤ 1) : ‖(A * chain f v).trace‖ ≤ 1 := by
  induction n generalizing A with
  | zero => simp at s
  | succ n ih =>
    let u := v 0
    let w : Fin n → ℂ := fun i => v i.succ
    let a := f 0
    let b : Fin n → Curve I := fun i => f i.succ
    rw [Fin.sum_univ_succ] at s
    have y : u.re + (∑ i, (w i).re) = 1 := s
    have t : ∀ i, 0 ≤ (w i).re := fun i => p i.succ
    have q : u.re ≤ 1 := by linarith only [y,sum_nonneg (s := univ) (fun i _ => t i)]
    rw [chain_cons,← Matrix.mul_assoc]
    rcases q.eq_or_lt with h|h
    · exact right_boundary A g a b w t u h
    let F (z : ℂ) := (A * a.val z * chain b (slide u w z)).trace
    have d : Differentiable ℂ F :=
      (((Entire.const A).mul a.analytic).mul (chain_entire b (slide u w) (slide_diff w))).trace
    have c (z : ℂ) (l : 0 ≤ z.re) (r : z.re ≤ 1) : ‖F z‖ ≤ Fintype.card I :=
      trace_bound (mat_mul (mat_mul g (a.contract z l))
        (chain_contract b _ (slide_nonneg h t r)))
    have lhs (z : ℂ) (e : z.re = 0) : ‖F z‖ ≤ 1 :=
      ih b (slide u w z) (slide_nonneg h t (e.trans_le zero_le_one)) (slide_sum h y e)
        _ (mat_mul g (a.contract z e.ge))
    have rhs (z : ℂ) (e : z.re = 1) : ‖F z‖ ≤ 1 :=
      right_boundary A g a b _ (slide_nonneg h t e.le) z e
    have result : ‖F u‖ ≤ 1 := strip_bound d c lhs rhs (p 0) h.le
    unfold F at result
    rw [slide_at] at result
    exact result

theorem normalized_trace (f : Fin n → Curve I) (v : Fin n → ℂ)
    (p : ∀ i, 0 ≤ (v i).re) (s : (∑ i, (v i).re) = 1) : ‖(chain f v).trace‖ ≤ 1 := by
  simpa only [one_mul] using chain_trace f v p s 1 mat_identity

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
