import KSVacuum.VarianceSymmetryPolynomial
import KSVacuum.SmoothExtensionArray

/-!
# Independent orthogonal changes on each link and compatibility with the smooth cutoff
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Radial
variable {I : Type} [Fintype I] (A : I → Triple →L[ℝ] Triple)
  (a : ∀ i, Orthogonal (A i))

def blocks : Space I →L[ℝ] Space I :=
  ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj k.2).comp ((A k.1).comp (sector k.1))

omit [Fintype I] in
theorem blocks_apply (x : Space I) (i : I) :
    sector i (blocks A x) = A i (sector i x) := rfl

include a

theorem blocks_orthogonal : Orthogonal (blocks A) := by
  intro x
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => a i (sector i x)

omit [Fintype I] in
theorem blocks_truncate (s : ℝ) (x : Space I) :
    truncate s (blocks A x) = blocks A (truncate s x) := by
  funext k
  rcases k with ⟨i,j⟩
  have t := covariant (s := s) (sector i x) (A i).toLinearMap (a i)
  exact congrFun t j

theorem blocks_polynomial {p : Space I → Space I} {U : Fields (I × Fin 3)}
    (d : Data p U) (z : ℝ) :
    polynomial (pullFields (blocks A) U) z = polynomial U z :=
  (blocks_orthogonal A a).polynomial_pull d z

end KSVacuum.Perturbed.Variance
