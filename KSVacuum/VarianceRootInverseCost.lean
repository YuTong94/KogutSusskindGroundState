import KSVacuum.VarianceRootForwardCost
import KSVacuum.VarianceRootBackCost
import KSVacuum.MorseExtension

/-!
# The inverse chart controlled on the full interior ball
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

def inverseCost (A R : ℝ) (K L : ℕ → ℝ) (V α c U : ℝ) (k : ℕ) :=
  inverseFamilyCost (forwardCost A R K L V α c U k) (2*rootCost V α c (2*U) k)
    (R/2) (clipRadius V α c U R k / 2)

variable [DecidableEq I]

def inverseAt (R : ℝ) (T : E → (I → ℝ) → ℝ) (y : E × (I → ℝ)) :=
  back (chart (averaged R (T y.1))) (closedBall 0 (R/2)) y.2

attribute [local irreducible] forwardCost inverseFamilyCost

variable (hx : x ∈ ball 0 (clipRadius V α c U R k/2))
include a e hx

theorem solves :
    inverseAt R T (z,x) ∈ ball 0 (R/2) ∧
      chart (averaged R (T z)) (inverseAt R T (z,x)) = x := by
  have q := a.well z e
  apply q.averaged_family.inner_inverse (contractions a.radius.le a.small).2 (half_pos a.radius) x
  apply closedBall_subset_closedBall
    (show clipRadius V α c U R k / 2 ≤ 2 * clipRadius V α c U R k by
      linarith [show 0 < clipRadius V α c U R k from
        q.averaged_family.cutScale_pos (half_pos a.radius)])
  exact ball_subset_closedBall hx

theorem inverse [CompleteSpace E] :
    Costed (inverseCost A R K L V α c U k) (z,x) (inverseAt R T) := by
  have q := (a.well z e).averaged_family
  have w := a.solves e hx
  apply cost_back (f := fun y => chart (averaged R (T y))) (S := closedBall 0 (R/2))
    (a.forward e w.1) w.2 (mul_nonneg (by norm_num) (q.center.rootCost_nonneg q.volume k))
    (mem_ball_zero_iff.mp w.1).le (mem_ball_zero_iff.mp hx).le (closedBall_mem_nhds_of_mem w.1)
  · filter_upwards [isOpen_ball.mem_nhds e] with y hy
    exact ((a.well y hy).averaged_family.inverse (contractions a.radius.le a.small).2).1
  · intro v
    have h := a.segment_lower e w.1 (t := 1) ⟨zero_le_one,le_rfl⟩ v
    simp only [blend,sub_self,zero_smul,zero_add,one_smul] at h
    rwa [← linear_apply,jacD_linear] at h

end MixedChart

end KSVacuum.Perturbed.Variance.Roots
