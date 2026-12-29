import KSVacuum.VarianceSymmetryFrame

/-!
# Covariance of the Laplacian and the ordered gradient contraction
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Hessian.Coordinates
variable {I : Type} [Fintype I] {T : (I → ℝ) →L[ℝ] (I → ℝ)}
variable {f g : (I → ℝ) → ℝ}

theorem pulled_gradient (T : (I → ℝ) →L[ℝ] (I → ℝ)) (a : ContDiff ℝ ∞ f)
    (x : I → ℝ) (i : I) :
    grad i (f ∘ T) x = pullVector T (fun j => grad j f (T x)) i := by
  have l := (a.contDiffAt (x := T x)).differentiableAt (by simp)
  rw [grad,(l.hasFDerivAt.comp x T.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  exact (linear_sum _ _).symm

theorem lap_hessian (a : ContDiff ℝ ∞ f) (x : I → ℝ) :
    lap f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (axis i) (axis i) := by
  have d := (a.fderiv_right (m := ∞) (by simp)).contDiffAt (x := x)
  unfold lap
  refine sum_congr rfl fun i _ => ?_
  let L := ContinuousLinearMap.apply ℝ ℝ (axis i)
  change fderiv ℝ (L ∘ fderiv ℝ f) x (axis i) = _
  rw [(L.hasFDerivAt.comp x (d.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

theorem pulled_diagonal (T : (I → ℝ) →L[ℝ] (I → ℝ)) (a : ContDiff ℝ ∞ f)
    (x : I → ℝ) (i : I) :
    fderiv ℝ (fderiv ℝ (f ∘ T)) x (axis i) (axis i) =
      fderiv ℝ (fderiv ℝ f) (T x) (T (axis i)) (T (axis i)) := by
  refine (iteratedFDeriv_two_apply (𝕜 := ℝ) (f ∘ T) x ![axis i,axis i]).symm.trans ?_
  rw [T.iteratedFDeriv_comp_right a x (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply]
  rfl

namespace Orthogonal
variable (h : Orthogonal T)
include h

theorem pull_join (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) :
    join (f ∘ T) (g ∘ T) = join f g ∘ T := by
  funext x
  simp only [join,Function.comp_apply,pulled_gradient T a,pulled_gradient T b]
  exact h.dual_pair (fun i => grad i f (T x)) (fun i => grad i g (T x))

theorem pull_lap (a : ContDiff ℝ ∞ f) : lap (f ∘ T) = lap f ∘ T := by
  funext x
  rw [Function.comp_apply,lap_hessian (a.comp T.contDiff),lap_hessian a]
  simp_rw [pulled_diagonal T a]
  apply Eq.trans _ (h.diagonal (matrix f (T x)))
  exact sum_congr rfl fun i _ => (matrix_form f (T x) (T (axis i)) (T (axis i))).symm

end Orthogonal

end KSVacuum.Perturbed.Variance
