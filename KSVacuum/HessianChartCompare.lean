import KSVacuum.HessianChartPoint

/-!
# A stationary point inherits the spatial insensitivity of the force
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

namespace Well
variable (t : Well G α c M V R L₀ s f) (q : Well G α c M V R L₀ s h)
include t

theorem sensitivity_nonneg : 0 ≤ sensitivity α c M V s :=
  mul_nonneg (div_nonneg (by norm_num) t.localized.gap.le)
    (price_nonneg t.family.volume t.localized.range.1 _)

theorem residual (b : y ∈ closedBall 0 R) :
    ‖point R f - y‖ ≤ sensitivity α c M V s * ‖force f y‖ := by
  have e := t.family.inverse_norm t.basin.mem b t.derivative
  rwa [t.stationary,zero_sub,norm_neg] at e

include q

theorem movement (p : ‖force f (point R h) - force h (point R h)‖ ≤ C) :
    ‖point R f - point R h‖ ≤ sensitivity α c M V s * C := by
  rw [q.stationary,sub_zero] at p
  exact (t.residual q.basin.mem).trans (mul_le_mul_of_nonneg_left p t.sensitivity_nonneg)

theorem response (i : I) (a : β ≤ decay α c M/2) (c₀ : 0 ≤ C)
    (p : ∀ j, |force f (point R h) j - force h (point R h) j| ≤
      C * exp (β * G.d i j)) :
    |point R f i - point R h i| ≤ C * sensitivity α c M V s := by
  refine t.family.response t.basin.mem q.basin.mem t.derivative i a c₀ (fun j => ?_)
  simpa only [t.stationary,q.stationary,Pi.zero_apply,zero_sub,sub_zero,abs_neg] using p j

end Well

end KSVacuum.Hessian.Coordinates
