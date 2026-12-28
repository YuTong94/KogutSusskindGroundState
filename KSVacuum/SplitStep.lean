import KSVacuum.Pulse

/-!
# One successful kinetic and potential step

An isometry J embeds the potential into a node space. Only the
compressed operator needs to approximate the desired potential.
The error bound is uniform over all input vectors.
-/

noncomputable section
namespace KSVacuum.Simulation
open Adiabatic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {K V : E →L[ℂ] E} {D : F →L[ℂ] F} {h A B ξ : ℝ}

def split (h : ℝ) (K : E →L[ℂ] E) (J : E →ₗᵢ[ℂ] F) (D : F →L[ℂ] F) :=
  pulse h K * sandwich J (pulse h D)

omit [CompleteSpace E] in
theorem split_identity (h : ℝ) (K V P Q : E →L[ℂ] E) :
    P * Q - linear h (K+V) = P * (Q - linear h V) + (P - linear h K) +
      (P-1) * ((-Adiabatic.phase h) • V) := by
  rw [linear,linear,linear,smul_add,mul_sub,mul_add,mul_one,sub_mul,one_mul]
  abel

structure Approximation (K V : E →L[ℂ] E) (J : E →ₗᵢ[ℂ] F) (D : F →L[ℂ] F)
    (A B ξ : ℝ) : Prop where
  ksym : K.toLinearMap.IsSymmetric
  dsym : D.toLinearMap.IsSymmetric
  kinetic : ‖K‖ ≤ A
  potential : ‖V‖ ≤ B
  diagonal : ‖D‖ ≤ B
  accuracy : ‖sandwich J D - V‖ ≤ ξ

namespace Approximation
variable {J : E →ₗᵢ[ℂ] F} (q : Approximation K V J D A B ξ)
include q

theorem contract (h : ℝ) : ‖split h K J D‖ ≤ 1 :=
  (prod_bound (pulse_contract q.ksym h)
    ((sandwich_bound J _).trans (pulse_contract q.dsym h))).trans_eq (one_mul _)

theorem step (hh : 0 ≤ h) :
    ‖split h K J D - linear h (K+V)‖ ≤ (h*(A+B))^2 + h*ξ := by
  rw [split,split_identity]
  have p : ‖(-Adiabatic.phase h) • V‖ ≤ h*B := by
    rw [norm_smul,phase_norm hh]
    exact mul_le_mul_of_nonneg_left q.potential hh
  have e := prod_bound (pulse_contract q.ksym h)
    (postselect J q.dsym hh q.diagonal q.accuracy)
  have f := prod_bound (pulse_near q.ksym hh q.kinetic) p
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans
    (add_le_add e (pulse_error q.ksym hh q.kinetic))) f).trans
  have k := mul_nonneg (mul_nonneg hh ((norm_nonneg _).trans q.kinetic))
    (mul_nonneg hh ((norm_nonneg _).trans q.potential))
  linarith only [k]

end Approximation
end KSVacuum.Simulation
