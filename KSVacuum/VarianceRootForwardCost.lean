import KSVacuum.VarianceRootAverageCost
import KSVacuum.VarianceRootCurveCost

/-!
# Joint bounds for the Morse chart and its free derivative
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}
variable {I : Type} [Fintype I] {x : I → ℝ} {T : E → (I → ℝ) → ℝ}

variable {G : Hessian.Grid I} {k : ℕ} {V α c U R : ℝ}
  (a : MixedChart G A α c U V R D k K L T)
  (e : z ∈ ball 0 A) (b : x ∈ ball 0 (R/2)) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)

open Matrix
open scoped MatrixOrder
namespace MixedChart

def principalCost (A R : ℝ) (K L : ℕ → ℝ) (V α c U : ℝ) (k : ℕ) :=
  opSquareCost (averageCost A R K L) V α c (2*U) k

def forwardCost (A R : ℝ) (K L : ℕ → ℝ) (V α c U : ℝ) (k : ℕ) :=
  mixedProduct (principalCost A R K L V α c U k) (fun _ => max (R/2) 1)

def differentialCost (A R : ℝ) (K L : ℕ → ℝ) (V α c U : ℝ) (k n : ℕ) :=
  forwardCost A R K L V α c U k (n+1)

attribute [local irreducible] averageCost opSquareCost mixedProduct

variable [DecidableEq I]
include a e b

theorem principal :
    Costed (principalCost A R K L V α c U k) (z,x)
      (fun y => linear (CFC.sqrt (averaged R (T y.1) y.2))) := by
  have q := (a.well z e).averaged_family
  exact op_square_cost (Q := fun y : E × (I → ℝ) => averaged R (T y.1) y.2)
    q.geometry q.volume (q.control _ (ball_subset_closedBall b))
    (isOpen_ball.prod isOpen_ball) ⟨e,b⟩ (fun _ h => (a.average h.1 h.2).smooth)
    (fun _ h => (a.well _ h.1).averaged_family.definite (ball_subset_closedBall h.2))
    (a.average e b)

theorem forward :
    Costed (forwardCost A R K L V α c U k) (z,x)
      (fun y => chart (averaged R (T y.1)) y.2) :=
  (a.principal e b).apply ((Costed.ident (mem_ball_zero_iff.mp b).le).second z)

theorem smooth_free :
    ContDiffAt ℝ ∞ (chart (averaged R (T z))) x :=
  (a.forward e b).smooth.comp (f := fun v => (z,v)) x (contDiffAt_const.prodMk contDiffAt_id)

theorem differential :
    Costed (differentialCost A R K L V α c U k) (z,x)
      (fun y => linear (jacD (chart (averaged R (T y.1))) y.2)) := by
  simp only [jacD_linear]
  exact Costed.right_derivative (U := fun y => chart (averaged R (T y))) (a.forward e b)

theorem segment_lower (ht : t ∈ Set.Icc (0:ℝ) 1) (v : I → ℝ) :
    ‖v‖ ≤ 2*rootCost V α c (2*U) k *
      ‖blend (CFC.sqrt (averaged R (T z) x)) (jacD (chart (averaged R (T z))) x) t *ᵥ v‖ :=
  blend_lower (a.well z e).averaged_family (contractions a.radius.le a.small).2 b
    ((a.smooth_free e b).differentiableAt (by simp)) ht v

end MixedChart

end KSVacuum.Perturbed.Variance.Roots
