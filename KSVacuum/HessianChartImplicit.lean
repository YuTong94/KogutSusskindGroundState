import KSVacuum.HessianChartInvertible

/-!
# The local implicit branch agrees with the unique stationary point in the cube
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
variable [DecidableEq I] [CompleteSpace E]

theorem implicit_point (pos : 0 < R) (r₀ : r ≠ 0)
    (w : ∀ᶠ b in 𝓝 a, Well G α c M V R L₀ s (F b))
    (q : ContDiffAt ℝ r (jointForce F) (a,point R (F a))) :
    ContDiffAt ℝ r (fun b => point R (F b)) a ∧
    HasStrictFDerivAt (fun b => point R (F b))
      (-(linear (matrix (F a) (point R (F a)))⁻¹) ∘L
        fderiv ℝ (fun b => force (F b) (point R (F a))) a) a := by
  have l := w.self_of_nhds
  have e : (r : WithTop ℕ∞) ≠ 0 := by exact_mod_cast r₀
  have d := q.differentiableAt e
  have u := l.invertible d
  let g := q.implicitFunction e u.1
  have y : g a = point R (F a) := q.implicitFunction_apply_self e u.1
  have m : ContDiffAt ℝ r g a := q.contDiffAt_implicitFunction e u.1
  have z : ∀ᶠ b in 𝓝 a, g b ∈ ball 0 R := by
    apply m.continuousAt.eventually (isOpen_ball.eventually_mem _)
    rw [y,mem_ball,dist_zero_right]
    exact l.half.trans_lt (half_lt_self pos)
  have eq : (fun b => point R (F b)) =ᶠ[𝓝 a] g := by
    have law : ∀ᶠ b in 𝓝 a, force (F b) (g b) = force (F a) (point R (F a)) :=
      q.eventually_apply_implicitFunction e u.1
    filter_upwards [law,w,z] with b hb w' z'
    exact (w'.identify (ball_subset_closedBall z') (hb.trans l.stationary)).symm
  refine ⟨m.congr_of_eventuallyEq eq,?_⟩
  have j := q.hasStrictFDerivAt_implicitFunction e u.1
  rw [← u.2,← parameter_partial d]
  exact j.congr_of_eventuallyEq eq.symm

end KSVacuum.Hessian.Coordinates
