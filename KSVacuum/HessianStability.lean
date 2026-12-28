import KSVacuum.ResolventPair

/-!
# A uniform Lipschitz estimate for both matrix functions
-/

noncomputable section
open Finset Real intervalIntegral
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]
open _root_.Unitary
variable {s : H.IsHermitian} {f g : ℝ → ℝ}
open scoped MatrixOrder
variable {A : ℝ → Mat I}

def sqrtSlope (V α c M : ℝ) (k : ℕ) := rootCost V α c M k + M * inverseSlope V α c M k

omit [DecidableEq I] in
theorem Localized.sqrtSlope_nonneg (h : Localized G α c M H) (hv : 0 ≤ V) (k : ℕ) :
    0 ≤ sqrtSlope V α c M k :=
  add_nonneg (h.rootCost_nonneg hv k) (mul_nonneg h.size (inverseSlope_nonneg _ _ _ _ _))

omit [DecidableEq I] in
theorem difference (H K P Q : Mat I) : H*P - K*Q = (H-K)*P + K*(P-Q) := by
  rw [Matrix.sub_mul,Matrix.mul_sub]
  abel

namespace Pair
variable (p : Pair G α c M η V L k H K)
include p

omit [DecidableEq I] in
theorem base : G.Bound η M K :=
  p.right.localize.lower (p.rate.trans (by linarith [p.right.range.2,p.right.exponent]))

theorem sqrt : G.Bound η (sqrtSlope V α c M k * L) (CFC.sqrt H - CFC.sqrt K) := by
  have h := (p.left.inverse_sqrt p.symH p.growth p.volume).lower p.rate
  have q := p.diff.mul h p.positive p.nonneg (p.left.rootCost_nonneg p.volume k)
  have u := p.base.mul p.inverse p.positive p.left.size
    (mul_nonneg (inverseSlope_nonneg _ _ _ _ _) p.nonneg)
  rw [root_product p.positive_left,root_product p.positive_right,difference]
  apply (q.add u).mono
  unfold sqrtSlope
  exact le_of_eq (by ring)

theorem logarithm : G.Bound η
    ((bill V α c M k + (M+1) * bill V α c M k ^ 2) * L)
    (cfc log H - cfc log K) := by
  have h := (segment.bound p.positive_left p.left p.growth p.volume).lower p.rate
  have q := p.diff.mul h p.positive p.nonneg (p.left.bill_nonneg p.volume k)
  have u := (p.base.sub (G.identity η)).mul (p.averaged segment (fun _ ht => ht.2)) p.positive
    (add_nonneg p.left.size zero_le_one) (mul_nonneg (sq_nonneg _) p.nonneg)
  rw [log_product p.positive_left,log_product p.positive_right,difference,sub_sub_sub_cancel_right]
  apply (q.add u).mono
  unfold bill
  exact le_of_eq (by ring)

end Pair
end KSVacuum.Hessian
