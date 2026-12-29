import KSVacuum.HessianChartJoint

/-!
# Identification of the inverse partial derivative with the localized matrix resolvent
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
open Metric
variable {G : Grid I} {c M R L₀ : ℝ}
open Matrix
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → (I → ℝ) → ℝ} {a : E}
variable [DecidableEq I] {H : Mat I}

theorem linear_inverse (u : IsUnit H.det) :
    (linear H).IsInvertible ∧ (linear H).inverse = linear H⁻¹ := by
  have l : linear H ∘L linear H⁻¹ = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [ContinuousLinearMap.comp_apply,linear_apply,mulVec_mulVec,
      mul_nonsing_inv _ u,one_mulVec,ContinuousLinearMap.id_apply]
  have m : linear H⁻¹ ∘L linear H = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [ContinuousLinearMap.comp_apply,linear_apply,mulVec_mulVec,
      nonsing_inv_mul _ u,one_mulVec,ContinuousLinearMap.id_apply]
  exact ⟨.of_inverse l m,ContinuousLinearMap.inverse_eq l m⟩

theorem Well.invertible (h : Well G α c M V R L₀ s (F a))
    (q : DifferentiableAt ℝ (jointForce F) (a,point R (F a))) :
    let T := fderiv ℝ (jointForce F) (a,point R (F a)) ∘L
      ContinuousLinearMap.inr ℝ E (I → ℝ)
    T.IsInvertible ∧ T.inverse = linear (matrix (F a) (point R (F a)))⁻¹ := by
  dsimp only
  rw [free_partial (h.smooth _ h.basin.mem) q]
  exact linear_inverse (unit h.localized.positive h.localized.gap)

end KSVacuum.Hessian.Coordinates
