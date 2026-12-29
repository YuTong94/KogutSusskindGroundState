import KSVacuum.NeumannPresentation
import KSVacuum.RectResponseExterior

/-!
# Agreement of Neumann forces from the exterior estimate in the free coordinates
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

theorem Decays.remote {F : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
    (d : P.Decays w 1 α C F) (p : 0 < α)
    (b : Curvature V w.parent) (a : Curvature W w.parent)
    (o : Agree (P.location i) S V W) (depth : 2*D ≤ S)
    {u : P.Scalar → ℝ} (h : ‖u‖ ≤ w.core) :
    Neumann.Remote P.scalarGrid (2*α) (2*C) D i
      (fun j => Coordinates.force (F W) u j - Coordinates.force (F V) u j) := by
  intro j
  rw [abs_sub_comm]
  rcases le_total D (P.scalarGrid.d i j) with t|t
  · rw [max_eq_right (sub_nonpos.mpr t)]
    simpa using d.shift_exterior b a p h o (η := 0) le_rfl p.le j
  rw [max_eq_left (sub_nonneg.mpr t)]
  refine (d.shift_exterior b a p h o p.le le_rfl j).trans ?_
  rw [mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (mul_nonneg zero_le_two d.nonneg)
  have u : 0 ≤ P.scalarGrid.d i j := by unfold Hessian.Grid.d; positivity
  linarith only [mul_le_mul_of_nonneg_left depth p.le,mul_nonneg p.le u]

theorem Decays.agreement {F : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
    (d : P.Decays w 1 α C F) (p : 0 < α)
    (b : Curvature V w.parent) (a : Curvature W w.parent)
    (o : Agree (P.location i) S V W) (depth : 2*D ≤ S)
    {B : Neumann.Box P.Scalar} {U L : Neumann.Potential P.Scalar}
    (box : B.carrier ⊆ closedBall 0 w.core)
    (v : Neumann.Presents B U (F V)) (r : Neumann.Presents B L (F W)) :
    Neumann.Agreement B U L P.scalarGrid (2*α) (2*C) D i := by
  intro x hx
  have h := box hx
  rw [mem_closedBall,dist_zero_right] at h
  simp only [r.grad x hx,v.grad x hx]
  exact d.remote p b a o depth h

end KSVacuum.Haar.Forest.Rect.Mesh
