import KSVacuum.HessianChartSchur

/-!
# Germs and precomposition of the scalar Hessian by a fixed linear change
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x : I → ℝ}
variable {r : ℕ} (G : Grid I) (j : Fin r → I)
open Real
variable {α β B C V : ℝ} {s : ℕ} {K L : (Fin r → I) → ℝ}
variable {y : I → ℝ} {h : (I → ℝ) → ℝ}
variable (T : (I → ℝ) →L[ℝ] (I → ℝ))
open Haar.Forest.Rect

theorem matrix_germ (e : f =ᶠ[𝓝 x] h) : matrix f x = matrix h x := by
  ext i k
  rw [← pair,← pair,entry,(e.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
  rfl

omit [Fintype I] in
theorem force_germ (e : f =ᶠ[𝓝 x] h) : force f x = force h x := by
  funext i
  rw [force,force,e.fderiv_eq]

theorem matrix_pull (b : ContDiffAt ℝ (↑(2:ℕ)) f 0) (u v : I → ℝ) :
    fderiv ℝ (fderiv ℝ (f ∘ T)) 0 u v = fderiv ℝ (fderiv ℝ f) 0 (T u) (T v) := by
  refine (iteratedFDeriv_two_apply (𝕜 := ℝ) (f ∘ T) 0 ![u,v]).symm.trans ?_
  rw [Jets.compose_right T (by simpa using b),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero,iteratedFDeriv_two_apply]
  rfl

theorem lower_pull (b : ContDiffAt ℝ (↑(2:ℕ)) f 0)
    (e : ∀ x, ∑ i, (T x i)^2 = ∑ i, x i^2) (t : Lower (matrix f 0) B) :
    Lower (matrix (f ∘ T) 0) B := by
  intro x
  rw [matrix_form,matrix_pull T b,← matrix_form,← e]
  exact t _

theorem entry_pull (b : ContDiffAt ℝ (↑(2:ℕ)) f 0) (i k : I) :
    matrix (f ∘ T) 0 i k = ∑ a, T (axis i) a * ∑ d, matrix f 0 a d * T (axis k) d := by
  change fderiv ℝ (fderiv ℝ (f ∘ T)) 0 (axis k) (axis i) = _
  rw [matrix_pull T b,← matrix_form]
  rfl

theorem force_pull (b : ContDiffAt ℝ (↑(1:ℕ)) f 0) (i : I) :
    force (f ∘ T) 0 i = ∑ a, force f 0 a * T (axis i) a := by
  have t : DifferentiableAt ℝ f (T 0) := by
    rw [map_zero]
    exact b.differentiableAt (by norm_num)
  have q := t.hasFDerivAt.comp 0 T.hasFDerivAt
  rw [force,q.fderiv,ContinuousLinearMap.comp_apply,map_zero]
  exact (linear_sum _ _).symm

end KSVacuum.Hessian.Coordinates
