import KSVacuum.HessianChartCompare
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Joint smoothness and the two partial derivatives of the force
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

def jointForce (F : E → (I → ℝ) → ℝ) (z : E × (I → ℝ)) := force (F z.1) z.2

theorem joint_force_formula (h : DifferentiableAt ℝ (Function.uncurry F) (a,x)) (i : I) :
    jointForce F (a,x) i = fderiv ℝ (Function.uncurry F) (a,x) (0,axis i) := by
  have t : HasFDerivAt (F a)
      (fderiv ℝ (Function.uncurry F) (a,x) ∘L ContinuousLinearMap.inr ℝ E (I → ℝ)) x :=
    h.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right a x)
  rw [jointForce,force,t.fderiv]
  rfl

theorem joint_force_smooth (q : ContDiffAt ℝ (↑r+1) (Function.uncurry F) (a,x)) :
    ContDiffAt ℝ r (jointForce F) (a,x) := by
  refine contDiffAt_pi.mpr fun i =>
    ((q.fderiv_right (m := r) le_rfl).clm_apply
      (contDiffAt_const (c := ((0:E),axis i)))).congr_of_eventuallyEq ?_
  have h : ContDiffAt ℝ 1 (Function.uncurry F) (a,x) := q.of_le (by simp)
  filter_upwards [h.eventually (by simp)] with y hy
  exact joint_force_formula (hy.differentiableAt (by norm_num)) i

theorem free_partial (h : ContDiffAt ℝ 2 (F a) x)
    (q : DifferentiableAt ℝ (jointForce F) (a,x)) :
    fderiv ℝ (jointForce F) (a,x) ∘L ContinuousLinearMap.inr ℝ E (I → ℝ) =
      linear (matrix (F a) x) := by
  have t : HasFDerivAt (force (F a))
      (fderiv ℝ (jointForce F) (a,x) ∘L ContinuousLinearMap.inr ℝ E (I → ℝ)) x :=
    q.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right a x)
  exact t.unique (derivative_force h)

theorem parameter_partial (q : DifferentiableAt ℝ (jointForce F) (a,x)) :
    fderiv ℝ (jointForce F) (a,x) ∘L ContinuousLinearMap.inl ℝ E (I → ℝ) =
      fderiv ℝ (fun b => force (F b) x) a := by
  have t : HasFDerivAt (fun b => force (F b) x)
      (fderiv ℝ (jointForce F) (a,x) ∘L ContinuousLinearMap.inl ℝ E (I → ℝ)) a :=
    q.hasFDerivAt.comp (f := fun b => (b,x)) a (hasFDerivAt_prodMk_left a x)
  exact t.fderiv.symm

end KSVacuum.Hessian.Coordinates
