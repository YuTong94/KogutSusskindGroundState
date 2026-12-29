import KSVacuum.MorseSquareRoot
import KSVacuum.StationaryChart

/-!
# Parameter regularity of the averaged Hessian and of the forward change of variables
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {α c M a b L V B R : ℝ} {k : ℕ}
  {G : Grid I} {Q : (I → ℝ) → Mat I} {E A W : (I → ℝ) → ℝ} {r : ℕ∞}
variable {x u : I → ℝ}

namespace Family
variable (h : Family G α c M V k R L Q)
include h

omit [DecidableEq I] h in
theorem radial_smooth
    (hq : ∀ z ∈ ball 0 R, ∀ i j, ContDiffAt ℝ r (fun y => Q y i j) z)
    (hx : x ∈ ball 0 R) (i j : I) :
    ContDiffAt ℝ r (fun y => radial Q y i j) x := by
  apply integral_entry_smooth (F := weighted Q) isOpen_ball hx _ i j
  intro z hz t ht a b
  have rr : 0 < R := by
    rw [mem_ball] at hz
    exact dist_nonneg.trans_lt hz
  have v := (convex_ball (0 : I → ℝ) R).smul_mem_of_zero_mem (mem_ball_self rr) hz ht
  simp only [weighted,Matrix.smul_apply,smul_eq_mul]
  exact (show ContDiffAt ℝ r (fun y : (I → ℝ) × ℝ => weight y.2) (z,t) by
    unfold weight; fun_prop).mul ((hq _ v a b).comp (f := fun y : (I → ℝ) × ℝ =>
      y.2 • y.1) (z,t) (by fun_prop))

theorem chart_smooth
    (hq : ∀ z ∈ ball 0 R, ∀ i j, ContDiffAt ℝ r (fun y => Q y i j) z)
    (hx : x ∈ ball 0 R) : ContDiffAt ℝ r (chart Q) x := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [chart,Matrix.mulVec,dotProduct]
  have hp : ∀ z ∈ ball 0 R, (Q z).PosDef :=
    fun _ hz => h.definite (ball_subset_closedBall hz)
  exact ContDiffAt.sum fun j _ => (principal_root_smooth isOpen_ball hx hp hq i j).mul
    (contDiffAt_apply ℝ (fun _ : I => ℝ) j x)

theorem coordinates_smooth
    (hq : ∀ z ∈ closedBall 0 R, ∀ i j, ContDiffAt ℝ r (fun y => Q y i j) z)
    (hu : ‖u‖ ≤ R/2) (hx : x ∈ ball 0 (R/2)) :
    ContDiffAt ℝ r (coordinates Q u) x := by
  have a := h.recenter hu
  apply a.average.chart_smooth _ hx
  intro z hz
  apply radial_smooth _ hz
  intro y hy i j
  exact (hq _ (in_cube hu (ball_subset_closedBall hy)) i j).comp
    (f := fun y => u+y) y (by fun_prop)

end Family

end KSVacuum.Hessian
