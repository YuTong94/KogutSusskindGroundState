import KSVacuum.RectNeumannCube

/-!
# The ordinary target margin and the two strict source tests
-/

noncomputable section
open Filter Topology Metric
open scoped Classical ContDiff NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Hessian Hessian.Coordinates Atlas Real
variable {k n m l N M T : ℕ}
variable {P : Mesh k N M T n m l}
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable {w : Window k} {α C R D : ℝ} {i : P.Scalar} {S : ℕ}
  {V W : Edge n m l → GroupQ}

namespace Band.Field
variable {F : (P.Scalar → ℝ) → ℝ} {z ρ c M E : ℝ} {B : Neumann.Box P.Scalar}
  (a : Field P w V z ρ α c M F B)
include a

omit a in
theorem field_width (w : Window k) (v : 0 < ρ) (u : 0 < z) : 0 < Cube.width (tubeWidth w ρ) z :=
  mul_pos (tubeWidth_pos v w) (Real.rpow_pos_of_pos u _)

theorem margin (v : 0 < ρ) (u : 0 < z) (j : P.Scalar) :
    B.lo j + Cube.width (tubeWidth w ρ) z ≤ a.x j ∧
      a.x j + Cube.width (tubeWidth w ρ) z ≤ B.hi j :=
  Neumann.ball_margin (field_width w v u).le (a.interior.trans a.inBox) j

theorem hit (v : 0 < ρ) (u : 0 < z) :
    Neumann.window a.x (Cube.width (tubeWidth w ρ) z) Set.univ ⊆
      P.tube w V (threshold ρ z) :=
  Neumann.ball_window (field_width w v u).le a.interior

theorem strict (v : 0 < ρ) (u : 0 < z) (s : 2 * angleCost k * ρ ≤ E)
    {J : Type} (ι : J → P.Scalar) :
    Neumann.Source B a.Q (P.tube w V (threshold ρ z)) ι (Cube.width E z) := by
  refine Neumann.source_ball a.stationary
    (a.interior (mem_closedBall_self (field_width w v u).le)) a.outer ?_ ι
  rw [← mul_assoc,threshold,← mul_assoc]
  exact mul_le_mul_of_nonneg_right s (Real.rpow_pos_of_pos u _).le

end Band.Field

end KSVacuum.Haar.Forest.Rect.Mesh
