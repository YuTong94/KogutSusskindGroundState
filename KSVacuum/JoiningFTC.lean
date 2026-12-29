import KSVacuum.JoiningAverage

/-!
# The exact average-Hessian equation and inverse formula for two stationary fields
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian

open Cube.Matrix Matrix Metric intervalIntegral
variable {I : Type} [Fintype I]
variable {α c M V L R η B U D : ℝ} {k : ℕ} {G : Grid I} {u v : I → ℝ}
  {Q : (I → ℝ) → Mat I} {F : (I → ℝ) → (I → ℝ)}
  {H : Mat I} {A : ℝ → Mat I}

theorem integral_action (h : Regular A) (x : I → ℝ) (i : I) :
    (integral A *ᵥ x) i = ∫ t in (0:ℝ)..1, (A t *ᵥ x) i := by
  have e (j : I) : ContinuousOn (fun t => A t i j * x j) (Set.uIcc 0 1) :=
    (h i j).mul continuousOn_const
  simp only [mulVec,dotProduct,integral,of_apply]
  rw [integral_finsetSum (fun j _ => (e j).intervalIntegrable)]
  simp only [integral_mul_const]

namespace Family
variable (h : Family G α c M V k R L Q) (a : u ∈ closedBall 0 R) (b : v ∈ closedBall 0 R)
  (d : ∀ x ∈ closedBall 0 R, HasFDerivAt F (linear (Q x)) x)
include h a b d

theorem segment_force : meanHessian Q u v *ᵥ (u-v) = F u - F v := by
  ext i
  have reg := h.joining_regular a b
  have t (s : ℝ) (hs : s ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => F (v+t • (u-v)) i) ((joining Q u v s *ᵥ (u-v)) i) s := by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have z := (d _ (segment_mem b a hs)).comp_hasDerivAt s
      ((radial_derivative (u-v) s).const_add v)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).hasFDerivAt.comp_hasDerivAt s z
  have e : ContinuousOn (fun t => (joining Q u v t *ᵥ (u-v)) i) (Set.uIcc (0:ℝ) 1) :=
    continuousOn_finsetSum _ (fun j _ => (reg i j).mul continuousOn_const)
  rw [meanHessian,integral_action reg,integral_eq_sub_of_hasDerivAt t e.intervalIntegrable]
  simp [add_sub_cancel]

variable [DecidableEq I]
theorem segment_inverse :
    u-v = (meanHessian Q u v)⁻¹ *ᵥ (F u - F v) := by
  have q := h.mean_localized a b
  rw [← h.segment_force a b d,mulVec_mulVec,nonsing_inv_mul _ (unit q.positive q.gap),one_mulVec]

end Family

end KSVacuum.Hessian
