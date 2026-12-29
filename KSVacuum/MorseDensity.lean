import KSVacuum.MorseRadii
import KSVacuum.SmoothExtensionPotential

/-!
# One smooth representative from the actual Jacobian on the smaller cube
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix Perturbed
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {α c M a b L V B R : ℝ} {k : ℕ}
  {G : Grid I} {Q : (I → ℝ) → Mat I} {E A W : (I → ℝ) → ℝ} {r : WithTop ℕ∞}

namespace Family
variable (h : Family G α c M V k R L Q)
  (hs : Small V α c M k L R) (hR : 0 < R)
include h hs hR

theorem inner_smooth
    (hf : ∀ x ∈ ball 0 R, ContDiffAt ℝ (r+1) (chart Q) x)
    (ha : ∀ x ∈ ball 0 R, ContDiffAt ℝ r A x)
    (w : I → ℝ) (hw : w ∈ closedBall 0 (2*cutScale V α c M R k)) :
    ContDiffAt ℝ r (transformed A (chart Q) R) w := by
  obtain ⟨x,hx,rfl⟩ := h.inner_preimage hs hR hw
  exact transformed_smooth (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)
    (h.inverse hs).1 (h.inverse hs).2.2 (hf x hx) (ha x hx)

theorem inner_inverse (w : I → ℝ) (hw : w ∈ closedBall 0 (2*cutScale V α c M R k)) :
    back (chart Q) (closedBall 0 R) w ∈ ball 0 R ∧
      chart Q (back (chart Q) (closedBall 0 R) w) = w := by
  obtain ⟨x,hx,rfl⟩ := h.inner_preimage hs hR hw
  rw [back_eq (h.inverse hs).1 (ball_subset_closedBall hx)]
  exact ⟨hx,rfl⟩

end Family

open Perturbed.Radial

def smoothRepresentative (Q : Space I → Mat (I × Fin 3)) (V α c M R : ℝ)
    (k : ℕ) (A : Space I → ℝ) :=
  transformed A (chart Q) R ∘ truncate (cutScale V α c M R k)

end KSVacuum.Hessian
