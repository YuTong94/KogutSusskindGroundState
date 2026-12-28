import KSVacuum.NeumannBochner
import KSVacuum.InverseDecay

/-!
# Coercivity of the mixed sum under a pointwise conjugated Hessian bound
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Cube.Matrix
variable {B : Box I} {P : Potential I} {w : I → ℝ} {c : ℝ}

def energy (M : Fn I →ₗ[ℝ] ℝ) (w : I → ℝ) (F : I → Fn I) : ℝ :=
  ∑ i, w i^2 * M (F i^2)

omit [DecidableEq I] in
theorem energy_nonneg (B : Box I) (U : Fn I) (w : I → ℝ) (F : I → Fn I) :
    0 ≤ energy (B.W U) w F :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (B.wsq _ _)

def Potential.hess (P : Potential I) (x : I → ℝ) (i j : I) := P.H i j x

/-- The directly tested quadratic form of the weighted potential. -/
def Curved (B : Box I) (P : Potential I) (w : I → ℝ) (c : ℝ) : Prop :=
  ∀ x ∈ B.carrier, ∀ y : I → ℝ,
    c * (∑ i, w i^2 * y i^2) ≤ ∑ i, w i^2 * (y i * act (P.hess x) y i)

theorem curved_one (h : ∀ x ∈ B.carrier, Lower (P.hess x) c) :
    Curved B P 1 c := by
  intro x hx y
  simpa using h x hx y

theorem curved_exp (h : ∀ x ∈ B.carrier, Lower (conjugate (P.hess x) w) c) :
    Curved B P (fun i => exp (w i)) c := by
  intro x hx y
  have e := h x hx (fun j => exp (w j)*y j)
  simp_rw [act_conjugate, mul_pow] at e
  refine e.trans_eq (sum_congr rfl fun i _ => ?_)
  ring

namespace Test
variable (v : Test B) (P : Potential I) (w : I → ℝ)

/-- Keep the square second derivatives, including the cross derivatives.
They control the continuation from the ordinary Laplacian. -/
theorem bochner_sum :
    B.W P.U (v.DW P w * v.D P) =
      (∑ i, w i ^ 2 * (∑ j, B.W P.U (v.h i j ^ 2))) +
      B.W P.U (∑ i, w i ^ 2 • (v.g i * ∑ j, P.H i j * v.g j)) := by
  simp only [DW, D, sum_mul, smul_mul_assoc, mul_sum, map_sum, map_smul,
    smul_eq_mul, bochner, sum_add_distrib, mul_add]
  congr 1 <;> rw [sum_comm]

variable {P w}

theorem bochner_lower (h : Curved B P w c) :
    (∑ i, w i ^ 2 * (∑ j, B.W P.U (v.h i j ^ 2))) + c * energy (B.W P.U) w v.g ≤
      B.W P.U (v.DW P w * v.D P) := by
  rw [v.bochner_sum]
  apply add_le_add_right
  have e : energy (B.W P.U) w v.g = B.W P.U (∑ i, w i ^ 2 • (v.g i ^ 2)) := by
    simp only [energy, map_sum, map_smul, smul_eq_mul]
  rw [e, ← smul_eq_mul, ← map_smul]
  apply B.wmono
  intro x hx
  simpa only [smul_apply, sum_apply, mul_apply,
    pow_apply, smul_eq_mul, act, Potential.hess] using h x hx (fun i => v.g i x)

theorem coercive (h : Curved B P w c) :
    c * energy (B.W P.U) w v.g ≤ B.W P.U (v.DW P w * v.D P) := by
  refine le_trans (le_add_of_nonneg_left ?_) (v.bochner_lower h)
  exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => B.wsq _ _)

theorem bochner_unweighted (h : Curved B P 1 c) :
    (∑ i, ∑ j, B.W P.U (v.h i j ^ 2)) + c * (∑ i, B.W P.U (v.g i ^ 2)) ≤
      B.W P.U (v.D P ^ 2) := by
  have e : v.DW P 1 = v.D P := v.DW_one P
  simpa [e, energy, pow_two] using v.bochner_lower h

end Test

end KSVacuum.Neumann
