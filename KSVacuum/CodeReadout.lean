import KSVacuum.CodeSynthesis
import KSVacuum.FlaggedState

/-!
# Composition and a single final validity test
-/

noncomputable section
namespace KSVacuum.Simulation

set_option maxRecDepth 8000

open Adiabatic ContinuousLinearMap
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {K V : E →L[ℂ] E} {D : F →L[ℂ] F} {h A B ξ η : ℝ}
  {J : E →ₗᵢ[ℂ] F}
variable {n i : ℕ} {T M L : ℝ} {H U : ℝ → E →L[ℂ] E} {G : ℕ → F →L[ℂ] F}

variable {U₁ U₂ : E →L[ℂ] E} {P Q : F →L[ℂ] F}

omit [CompleteSpace E] [CompleteSpace F] in
theorem code_product (c : ‖Q‖ ≤ 1) (u : ‖U₁‖ ≤ 1)
    (p : ‖P.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp U₁‖ ≤ A)
    (q : ‖Q.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp U₂‖ ≤ B) :
    ‖(Q*P).comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp (U₂*U₁)‖ ≤ A+B := by
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (Q.comp (J.toContinuousLinearMap.comp U₁)) _).trans
  apply add_le_add
  · change ‖Q.comp (P.comp J.toContinuousLinearMap) - _‖ ≤ _
    rw [← comp_sub]
    exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) c).trans p)
  change ‖(Q.comp J.toContinuousLinearMap).comp U₁ -
    (J.toContinuousLinearMap.comp U₂).comp U₁‖ ≤ _
  rw [← sub_comp]
  exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) u).trans q)

theorem readout (p : ‖P.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp U₁‖ ≤ A) :
    ‖sandwich J P - U₁‖ ≤ A := by
  have r : (adjoint J.toContinuousLinearMap).comp
      (P.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp U₁) =
      sandwich J P - U₁ := by
    ext1 x
    simp only [comp_apply,sub_apply,map_sub,sandwich,LinearIsometry.coe_toContinuousLinearMap,
      LCU.cancel]
  rw [← r]
  apply (opNorm_comp_le _ _).trans
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) J.norm_toContinuousLinearMap_le).trans p

theorem readout_state {w x : E} (h : ‖w-x‖ ≤ ξ) (hx : ‖x‖ = 1)
    (d : ‖P‖ ≤ 1) (c : ‖Q‖ ≤ 1) (u : ‖U₁‖ ≤ 1)
    (p : ‖P.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp U₁‖ ≤ A)
    (q : ‖Q.comp J.toContinuousLinearMap - J.toContinuousLinearMap.comp U₂‖ ≤ B) :
    ‖sandwich J (Q*P) w - U₂ (U₁ x)‖ ≤ ξ+(A+B) := by
  have l : ‖sandwich J (Q*P)‖ ≤ 1 :=
    (sandwich_bound J (Q*P)).trans ((prod_bound c d).trans_eq (one_mul _))
  have r := step_state l (readout (code_product c u p q)) h hx
  rw [LCU.product_apply] at r
  exact r

end KSVacuum.Simulation
