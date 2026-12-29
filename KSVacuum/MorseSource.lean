import KSVacuum.MorseLoss
import KSVacuum.SmoothExtensionLocalized

/-!
# Identifying the four extended orders with the forward determinant formula
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix Perturbed Perturbed.Radial
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {α c M a b L V B R : ℝ} {k : ℕ}
  {G : Grid (I × Fin 3)} {Q : Space I → Mat (I × Fin 3)}
  {f E A W : Space I → ℝ}

namespace Coordinates
open Perturbed.Variance
variable {U : Fields (I × Fin 3)} {z D C : ℝ}
variable {ε B₀ C₀ D₀ : ℝ} {j : ℕ}

def forwardLog (R : ℝ) (f : Space I → ℝ) (x : Space I) :=
  log |(fderiv ℝ (chart (averaged R f)) x).det|

def source (R : ℝ) (f : Space I → ℝ) (U : Fields (I × Fin 3)) : Fields (I × Fin 3) :=
  fun j => if j = 0 then fun x => shifted R f (U j) x + forwardLog R f x
    else shifted R f (U j)

def inverseField (R : ℝ) (f : Space I → ℝ) :=
  back (chart (averaged R f)) (closedBall 0 (R/2))

namespace Well
variable (t : Well G α c M V R L k f)
  (hr : 0 < R) (hc : R ≤ cubeSize V α c M L k)
  (hf : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ f z)
  (ha : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ A z)
include t hr hc hf

theorem forward_value (A : Space I → ℝ) {y : Space I}
    (hy : y ∈ closedBall 0 (2*clipRadius V α c M R k)) :
    localPotential R f A y =
      shifted R f A (inverseField R f y) + forwardLog R f (inverseField R f y) := by
  have h := t.averaged_family
  have b := (contractions hr.le hc).2
  obtain ⟨x,hx,rfl⟩ := h.inner_preimage b (half_pos hr) hy
  have v := t.forward_smooth hf x hx
  have a := mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  rw [localPotential,transformed_value _ a (h.inverse b).1 (h.inverse b).2.2 v (by simp),
    inverseField,back_eq (h.inverse b).1 (ball_subset_closedBall hx)]
  rfl

theorem input_formula (U : Fields (I × Fin 3)) (j : ℕ) :
    inputs V α c M R k f U j =
      (source R f U j ∘ inverseField R f) ∘ truncate (clipRadius V α c M R k) := by
  funext x
  let y := truncate (clipRadius V α c M R k) x
  have e (A : Space I → ℝ) : extended V α c M R k f A x =
      shifted R f A (inverseField R f y) + forwardLog R f (inverseField R f y) :=
    t.forward_value hr hc hf A (truncate_mem (t.clip_pos hr) x)
  rw [inputs,source]
  split
  · exact e _
  simp only [e,shifted,Function.comp_apply,add_sub_add_right_eq_sub,sub_zero]
  rfl

end Well
end Coordinates

end KSVacuum.Hessian
