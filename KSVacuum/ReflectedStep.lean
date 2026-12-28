import KSVacuum.ReflectedPulse

/-!
# Full grid-space evolution for one kinetic pulse and two reflected half-pulses
-/

noncomputable section
namespace KSVacuum.Simulation

set_option maxRecDepth 8000

open Adiabatic ContinuousLinearMap
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {K V : E →L[ℂ] E} {D : F →L[ℂ] F} {h A B ξ η : ℝ}
  (J : E →ₗᵢ[ℂ] F)

def codeStep (h : ℝ) (K : E →L[ℂ] E) (J : E →ₗᵢ[ℂ] F) (D : F →L[ℂ] F) :=
  extendGate J (pulse h K) * reflected J (pulse (h/2) D)

theorem codeStep_unitary (a : K.toLinearMap.IsSymmetric) (b : D.toLinearMap.IsSymmetric)
    (h : ℝ) : codeStep h K J D ∈ unitary (F →L[ℂ] F) :=
  (unitary _).mul_mem (extend_unitary J (pulse_unitary a h))
    (reflected_unitary J (pulse_unitary b (h/2)))

theorem codeStep_formula (h : ℝ) (K V : E →L[ℂ] E) (Q : F →L[ℂ] F) :
    (extendGate J (pulse h K) * Q).comp J.toContinuousLinearMap -
      J.toContinuousLinearMap.comp (linear h (K+V)) =
    (extendGate J (pulse h K)).comp (Q.comp J.toContinuousLinearMap -
      J.toContinuousLinearMap.comp (linear h V)) +
    J.toContinuousLinearMap.comp (pulse h K - linear h K) +
    J.toContinuousLinearMap.comp ((pulse h K - 1) * ((-Adiabatic.phase h) • V)) := by
  have a := split_identity h K V (pulse h K) (linear h V)
  rw [sub_self,mul_zero,zero_add] at a
  ext1 v
  simp only [comp_apply,LinearIsometry.coe_toContinuousLinearMap,LCU.product_apply,sub_apply,
    add_apply,map_sub,extend_code]
  have r := DFunLike.congr_fun a v
  simp only [sub_apply,add_apply,LCU.product_apply] at r
  rw [add_assoc,← map_sub J,← map_sub J,← map_add J,← r,map_sub]
  abel

namespace Approximation
variable {J : E →ₗᵢ[ℂ] F} (q : Approximation K V J D A B ξ)
include q

theorem code_step (hh : 0 ≤ h) :
    ‖(codeStep h K J D).comp J.toContinuousLinearMap -
      J.toContinuousLinearMap.comp (linear h (K+V))‖ ≤ (h*(A+B))^2 + h*ξ := by
  rw [codeStep,codeStep_formula]
  have p : ‖(-Adiabatic.phase h) • V‖ ≤ h*B := by
    rw [norm_smul,phase_norm hh]
    exact mul_le_mul_of_nonneg_left q.potential hh
  have u := CStarRing.norm_le_one_of_mem_unitary (extend_unitary J (pulse_unitary q.ksym h))
  have b := reflected_error J q.dsym hh q.diagonal q.accuracy
  have e := (opNorm_comp_le _ _).trans (mul_le_mul u b (norm_nonneg _) zero_le_one)
  have v := (norm_code_left J _).trans (pulse_error q.ksym hh q.kinetic)
  have f := (norm_code_left J _).trans (prod_bound (pulse_near q.ksym hh q.kinetic) p)
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add e v)) f).trans
  have k := mul_nonneg (mul_nonneg hh ((norm_nonneg _).trans q.kinetic))
    (mul_nonneg hh ((norm_nonneg _).trans q.potential))
  linarith only [k]

end Approximation

end KSVacuum.Simulation
