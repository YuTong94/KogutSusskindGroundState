import KSVacuum.HessianSup

/-!
# Freezing the derivative on a cube
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]
open Metric
variable {R : ℝ} {F : (I → ℝ) → (I → ℝ)} {x y z : I → ℝ}

structure Frozen (F : (I → ℝ) → (I → ℝ)) (H : Mat I) (R M : ℝ) : Prop where
  nonneg : 0 ≤ M
  invertible : IsUnit H.det
  bound : ∀ x, ‖H⁻¹ *ᵥ x‖ ≤ M*‖x‖
  small : ∀ x ∈ closedBall 0 R, ∀ y ∈ closedBall 0 R,
    M * ‖F x - F y - H *ᵥ (x-y)‖ ≤ (1/2)*‖x-y‖

theorem freeze (D : (I → ℝ) → Mat I) (hl : 0 ≤ L) (hm : 0 ≤ M) (u : IsUnit H.det)
    (v : ∀ x, ‖H⁻¹ *ᵥ x‖ ≤ M*‖x‖) (h : M*L ≤ 1/2)
    (d : ∀ x ∈ closedBall 0 R, HasFDerivWithinAt F (linear (D x)) (closedBall 0 R) x)
    (e : ∀ x ∈ closedBall 0 R, Schur (D x-H) L) : Frozen F H R M := by
  refine ⟨hm,u,v,fun _ hx _ hy => ?_⟩
  apply (mul_le_mul_of_nonneg_left (remainder D hl d e hx hy) hm).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

def iterate (F : (I → ℝ) → (I → ℝ)) (H : Mat I) (z x : I → ℝ) :=
  x - H⁻¹ *ᵥ (F x - z)

namespace Frozen
variable (h : Frozen F H R M)
include h

theorem contraction (z : I → ℝ) (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R) :
    ‖iterate F H z x - iterate F H z y‖ ≤ (1/2)*‖x-y‖ := by
  have a := (h.bound _).trans (h.small x hx y hy)
  rw [mulVec_sub,mulVec_mulVec,nonsing_inv_mul H h.invertible,one_mulVec,norm_sub_rev] at a
  rw [iterate,iterate,sub_sub_sub_comm,← mulVec_sub,sub_sub_sub_cancel_right]
  exact a

theorem fixed (z x : I → ℝ) : Function.IsFixedPt (iterate F H z) x ↔ F x = z := by
  change x - H⁻¹ *ᵥ (F x - z) = x ↔ _
  rw [sub_eq_self]
  constructor
  · intro e
    have p := congrArg (fun v => H *ᵥ v) e
    change H *ᵥ (H⁻¹ *ᵥ (F x - z)) = H *ᵥ (0 : I → ℝ) at p
    rwa [mulVec_mulVec,mul_nonsing_inv H h.invertible,one_mulVec,mulVec_zero,sub_eq_zero] at p
  intro e
  rw [e,sub_self,mulVec_zero]

theorem inverse_bound (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R) :
    ‖x-y‖ ≤ 2*M*‖F x - F y‖ := by
  have a := h.contraction (F y) hx hy
  rw [show iterate F H (F y) y = y from (h.fixed _ _).mpr rfl,
    iterate,sub_right_comm] at a
  linarith only [a,h.bound (F x - F y),norm_sub_norm_le (x-y) (H⁻¹ *ᵥ (F x - F y))]

end Frozen
end KSVacuum.Hessian
