import KSVacuum.LinkPolynomials

/-!
# The finite-dimensional Haar cutoff on one link

Representatives are continuous. Full support gives uniqueness even
though the vectors are constructed in L².
-/

noncomputable section
open Finset MeasureTheory Module
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Tensor
open Test Haar

def toWave : Functions₁ →L[ℂ] Single := ContinuousMap.toLp _ _ _
def subspace (n : ℕ) := (polys n).map toWave.toLinearMap

instance finite_subspace (n : ℕ) : FiniteDimensional ℂ (subspace n) := by
  unfold subspace
  infer_instance

end KSVacuum.Physical.Tensor
