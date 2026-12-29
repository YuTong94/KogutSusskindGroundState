import KSVacuum.HessianChartBasin
import KSVacuum.JoiningResponse

/-!
# Canonical stationary points in a closed coordinate cube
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

def point (R : ℝ) (f : (I → ℝ) → ℝ) :=
  Classical.epsilon fun x => x ∈ closedBall 0 R ∧ force f x = 0

theorem Basin.mem (e : Basin α c M V R s f x) : x ∈ closedBall 0 R := by
  have b := e.2.2.1
  rw [mem_closedBall,dist_zero_right]
  linarith [norm_nonneg x]

theorem Basin.eq_point (e : Basin α c M V R s f x) : x = point R f := by
  have q : point R f ∈ closedBall 0 R ∧ force f (point R f) = 0 :=
    Classical.epsilon_spec (p := fun x => x ∈ closedBall 0 R ∧ force f x = 0)
      ⟨x,e.mem,e.1⟩
  exact (e.2.2.2.1 _ q.1 q.2).symm

structure Well (G : Grid I) (α c M V R L : ℝ) (s : ℕ) (f : (I → ℝ) → ℝ) : Prop where
  family : Family G α c M V s R L (matrix f)
  smooth : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ 2 f x
  basin : Basin α c M V R s f (point R f)

namespace Well
variable (t : Well G α c M V R L₀ s f)
include t

theorem derivative : ∀ x ∈ closedBall 0 R, HasFDerivAt (force f) (linear (matrix f x)) x :=
  fun x h => derivative_force (t.smooth x h)

theorem localized : Localized G α c M (matrix f (point R f)) :=
  t.family.control _ t.basin.mem

theorem stationary : force f (point R f) = 0 := t.basin.1

theorem half : ‖point R f‖ ≤ R/2 := t.basin.2.2.1

theorem identify (b : x ∈ closedBall 0 R) (e : force f x = 0) :
    x = point R f := t.basin.2.2.2.1 x b e

end Well

end KSVacuum.Hessian.Coordinates
