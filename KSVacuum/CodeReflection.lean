import KSVacuum.ObliviousAmplification
import KSVacuum.SynthesizedSteps

/-!
# Reflection about the grid code and unitary extension of a kinetic pulse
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

theorem pulse_unitary (a : K.toLinearMap.IsSymmetric) (h : ℝ) :
    pulse h K ∈ unitary (E →L[ℂ] E) := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have b : star K = K := isSelfAdjoint_iff_isSymmetric.mpr a
  have w : star (-Adiabatic.phase h) = -(-Adiabatic.phase h) := by
    simp [Adiabatic.phase]
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff,star_smul,b,w,neg_smul]

def codeReflection := LCU.project J + LCU.project J - 1

theorem reflect_unitary : codeReflection J ∈ unitary (F →L[ℂ] F) := by
  rw [codeReflection,← neg_sub]
  exact LCU.neg_unitary (LCU.reflection (LCU.project_sq J) (LCU.project_star J))

theorem reflect_code (v : E) : codeReflection J (J v) = J v := by
  rw [codeReflection,sub_apply,add_apply,LCU.project_apply,LCU.cancel,one_def,id_apply,
    add_sub_cancel_right]

theorem reflect_bound : ‖codeReflection J‖ ≤ 1 :=
  CStarRing.norm_le_one_of_mem_unitary (reflect_unitary J)

def codeLift (K : E →L[ℂ] E) : F →L[ℂ] F :=
  J.toContinuousLinearMap.comp (K.comp (adjoint J.toContinuousLinearMap))

def extendGate (U : E →L[ℂ] E) : F →L[ℂ] F := codeLift J U + (1-LCU.project J)

theorem extend_apply (U : E →L[ℂ] E) (v : F) :
    extendGate J U v =
      J (U (adjoint J.toContinuousLinearMap v)) + (v-J (adjoint J.toContinuousLinearMap v)) :=
  rfl

theorem extend_code (U : E →L[ℂ] E) (v : E) : extendGate J U (J v) = J (U v) := by
  rw [extend_apply,LCU.cancel,sub_self,add_zero]

theorem extend_mul (U V : E →L[ℂ] E) :
    extendGate J (U*V) = extendGate J U * extendGate J V := by
  ext1 w
  simp only [LCU.product_apply,extend_apply,map_add,map_sub,LCU.cancel,sub_self,add_zero]
  abel

theorem extend_one : extendGate J 1 = 1 := by
  ext1 w
  rw [extend_apply,one_def,id_apply,one_def,id_apply,add_sub_cancel]

theorem extend_star (U : E →L[ℂ] E) : star (extendGate J U) = extendGate J (star U) := by
  rw [extendGate,extendGate,star_add,star_sub,star_one,LCU.project_star,
    codeLift,codeLift,star_eq_adjoint,adjoint_comp,adjoint_comp,adjoint_adjoint,star_eq_adjoint]
  rfl

theorem extend_unitary {U : E →L[ℂ] E} (h : U ∈ unitary (E →L[ℂ] E)) :
    extendGate J U ∈ unitary (F →L[ℂ] F) := by
  rw [Unitary.mem_iff,extend_star,← extend_mul,← extend_mul,h.1,h.2,extend_one]
  exact ⟨rfl,rfl⟩

end KSVacuum.Simulation
