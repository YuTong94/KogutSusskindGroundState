import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith

/-!
# Analytic matrix families for the finite trace Hölder inequality
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace Schatten
variable {I : Type}

abbrev Mat (I : Type) := Matrix I I ℂ

def Entire (f : ℂ → Mat I) :=
  ∀ i j : I, Differentiable ℂ (fun z => f z i j)

theorem Entire.const (A : Mat I) : Entire (fun _ => A) :=
  fun _ _ => differentiable_const _

theorem Entire.mul [Fintype I] {f g : ℂ → Mat I} (a : Entire f) (b : Entire g) :
    Entire (fun z => f z * g z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum (fun k _ => (a i k).mul (b k j))

theorem Entire.trace [Fintype I] {f : ℂ → Mat I} (a : Entire f) :
    Differentiable ℂ (fun z => (f z).trace) := by
  simp only [Matrix.trace,diag_apply]
  exact Differentiable.fun_sum (fun i _ => a i i)

theorem Entire.comp {f : ℂ → Mat I} {g : ℂ → ℂ}
    (a : Entire f) (b : Differentiable ℂ g) : Entire (fun z => f (g z)) :=
  fun i j => (a i j).comp b

variable [Fintype I] [DecidableEq I]

theorem mat_mul {A B : Mat I} (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1) : ‖A*B‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg B) a).trans b)

theorem mat_diag {v : I → ℂ} (a : ∀ i, ‖v i‖ ≤ 1) : ‖diagonal v‖ ≤ 1 := by
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr a

theorem mat_identity : ‖(1 : Mat I)‖ ≤ 1 := by
  rw [← diagonal_one]
  exact mat_diag fun _ => by simp

theorem trace_bound {A : Mat I} (h : ‖A‖ ≤ 1) : ‖A.trace‖ ≤ Fintype.card I := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  simpa only [diag_apply,sum_const,card_univ,nsmul_eq_mul,mul_one] using
    (sum_le_sum (s := univ) (fun i _ => (norm_apply_le_l2_opNorm A i i).trans h))

/-- A matrix factor with operator norm at most one on the right
half-plane and nuclear norm at most one on the line Re z = 1. -/
structure Curve (I : Type) [Fintype I] [DecidableEq I] where
  val : ℂ → Mat I
  analytic : Entire val
  contract : ∀ z : ℂ, 0 ≤ z.re → ‖val z‖ ≤ 1
  boundary : ∀ z : ℂ, z.re = 1 → ∀ A : Mat I, ‖A‖ ≤ 1 → ‖(A * val z).trace‖ ≤ 1

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
