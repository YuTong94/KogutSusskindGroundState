import KSVacuum.CodeReflection

/-!
# Two reflections cancel the first-order amplitude leaving the code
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

omit [CompleteSpace E] [CompleteSpace F] in
theorem norm_code_left (U : E →L[ℂ] E) : ‖J.toContinuousLinearMap.comp U‖ ≤ ‖U‖ :=
  (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) J.norm_toContinuousLinearMap_le)

omit [CompleteSpace E] [CompleteSpace F] in
theorem norm_code_right (V : F →L[ℂ] F) : ‖V.comp J.toContinuousLinearMap‖ ≤ ‖V‖ :=
  (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) J.norm_toContinuousLinearMap_le)

omit [CompleteSpace E] in
theorem linear_halves (h : ℝ) (V : E →L[ℂ] E) :
    linear h V = linear (h/2) V + linear (h/2) V - 1 := by
  have a : -Adiabatic.phase h = -Adiabatic.phase (h/2) + -Adiabatic.phase (h/2) := by
    unfold Adiabatic.phase
    push_cast
    ring
  rw [linear,linear,a,add_smul]
  abel

def reflected (Q : F →L[ℂ] F) := Q * codeReflection J * Q * codeReflection J

theorem reflected_unitary {Q : F →L[ℂ] F} (a : Q ∈ unitary (F →L[ℂ] F)) :
    reflected J Q ∈ unitary (F →L[ℂ] F) :=
  (unitary _).mul_mem ((unitary _).mul_mem ((unitary _).mul_mem a (reflect_unitary J)) a)
    (reflect_unitary J)

theorem reflected_formula (Q : F →L[ℂ] F) (h : ℝ) (V : E →L[ℂ] E) :
    (reflected J Q).comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp (linear h V) =
      let U := J.toContinuousLinearMap.comp (sandwich J Q - linear (h/2) V)
      (U+U) + ((Q-1)*codeReflection J*(Q-1)).comp J.toContinuousLinearMap := by
  ext1 v
  rw [linear_halves h]
  simp only [reflected,comp_apply,LinearIsometry.coe_toContinuousLinearMap,LCU.product_apply,
    reflect_code,sub_apply,add_apply,one_def,id_apply,map_add,map_sub]
  simp only [codeReflection,sub_apply,add_apply,LCU.project_apply,one_def,id_apply,
    sandwich,comp_apply,LinearIsometry.coe_toContinuousLinearMap,map_sub]
  abel

theorem reflected_error (a : D.toLinearMap.IsSymmetric) (hh : 0 ≤ h) (k : ‖D‖ ≤ B)
    (b : ‖sandwich J D - V‖ ≤ ξ) :
    ‖(reflected J (pulse (h/2) D)).comp J.toContinuousLinearMap -
      J.toContinuousLinearMap.comp (linear h V)‖ ≤ (h*B)^2 + h*ξ := by
  have t : 0 ≤ h/2 := by positivity
  have u := (norm_code_left J _).trans (postselect J a t k b)
  have v := pulse_near a t k
  have w := (norm_code_right J _).trans (prod_bound (prod_bound v (reflect_bound J)) v)
  rw [reflected_formula]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add u u)) w).trans
  linarith [sq_nonneg (h*B)]

end KSVacuum.Simulation
