import KSVacuum.HessianChartSchur
import KSVacuum.CubeQuadratic

/-!
# A single stationary chart and local partition identity for a scalar action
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
open MeasureTheory Metric
open scoped MatrixOrder NNReal
variable [DecidableEq I] {c M R L₀ : ℝ}

def Basin (α c M V R : ℝ) (s : ℕ) (f : (I → ℝ) → ℝ) (u : I → ℝ) : Prop :=
  Coordinates.force f u = 0 ∧
  ‖u‖ ≤ 2*sensitivity α c M V s * ‖Coordinates.force f 0‖ ∧ ‖u‖ ≤ R/2 ∧
  (∀ y ∈ closedBall 0 R, Coordinates.force f y = 0 → y = u) ∧
  (∀ x ∈ closedBall 0 R, f u + c/2 * ∑ i, (x i-u i)^2 ≤ f x) ∧
  (∀ x ∈ closedBall 0 (R/2),
    f (u+x) = f u + (∑ i, (coordinates (matrix f) u x i)^2)/2) ∧
  Set.InjOn (coordinates (matrix f) u) (closedBall 0 (R/2)) ∧
  (∀ z : I → ℝ, 2*rootCost V α c (2*M) s*‖z‖ ≤ R/2 →
    ∃! x, x ∈ closedBall 0 (R/2) ∧ coordinates (matrix f) u x = z) ∧
  ∀ (A : (I → ℝ) → ℝ), ContinuousOn A (closedBall 0 R) → ∀ t : ℝ, 0 < t →
    let D := coordinates (matrix f) u '' closedBall 0 (R/2)
    let ρ := relativeDensity (matrix f) u R A t
    IntegrableOn ρ D ∧ 0 < (∫ w in D, ρ w) ∧
      -log (∫ x in closedBall 0 (R/2), exp (-f (u+x)/t - A (u+x))) =
        f u/t - log (∫ w in D, ρ w)

theorem basin (v : Comparison G α c M V s R L₀ (matrix f) I) (hr : 0 < R)
    (d : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ (↑(2:ℕ)) f x)
    (b : R ≤ cubeSize V α (c/2) M L₀ s)
    (j : ‖Coordinates.force f 0‖ ≤ Hessian.force V α (c/2) M R s) :
    ∃ u, Basin α (c/2) M V R s f u := by
  have a (x) (h : x ∈ closedBall 0 R) :=
    derivative ((d _ h).differentiableAt (by norm_num))
  have t := v.integrate hr a (fun _ h => derivative_force (d _ h)) b j
  rw [show c/4 = c/2/2 by ring] at t
  exact t

end KSVacuum.Hessian.Coordinates
