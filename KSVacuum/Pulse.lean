import KSVacuum.SimulationTaylor

/-!
# Constant Hermitian pulses

The exact exponential is contractive and within (hM)² of the
linear term. These bounds survive compression by an isometry.
-/

noncomputable section
open Set ContinuousLinearMap
namespace KSVacuum.Simulation
open Adiabatic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {H : E →L[ℂ] E} {h M ξ : ℝ}

def sweep (h : ℝ) (H : E →L[ℂ] E) (t : ℝ) :=
  NormedSpace.exp (t • ((-Adiabatic.phase h) • H))

def pulse (h : ℝ) (H : E →L[ℂ] E) := NormedSpace.exp ((-Adiabatic.phase h) • H)

theorem sweep_path (hs : H.toLinearMap.IsSymmetric) (h : ℝ) :
    UnitaryPath (fun _ => H) h (sweep h H) := by
  refine ⟨fun _ _ => hs,by rw [sweep,zero_smul,NormedSpace.exp_zero],fun t _ => ?_⟩
  have k := hasDerivAt_exp_smul_const' ((-Adiabatic.phase h) • H) t
  rw [smul_mul_assoc] at k
  exact k

omit [CompleteSpace E] in
theorem sweep_last (h : ℝ) (H : E →L[ℂ] E) : sweep h H 1 = pulse h H := by
  rw [sweep,one_smul,pulse]

theorem pulse_contract (hs : H.toLinearMap.IsSymmetric) (h : ℝ) : ‖pulse h H‖ ≤ 1 := by
  rw [← sweep_last]
  exact (sweep_path hs h).norm ⟨zero_le_one,le_rfl⟩

omit [CompleteSpace E] in
theorem stationary (k : ‖H‖ ≤ M) : Bounds (fun _ => H) M 0 :=
  ⟨fun _ _ => k,fun _ _ => ⟨0,hasDerivWithinAt_const _ _ _,(norm_zero).le⟩⟩

theorem pulse_near (hs : H.toLinearMap.IsSymmetric) (hh : 0 ≤ h) (k : ‖H‖ ≤ M) :
    ‖pulse h H - 1‖ ≤ h*M := by
  have u := sweep_path hs h
  have e := path_change u (stationary k) hh (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  rwa [sweep_last,u.initial,sub_zero,mul_one] at e

theorem pulse_error (hs : H.toLinearMap.IsSymmetric) (hh : 0 ≤ h) (k : ‖H‖ ≤ M) :
    ‖pulse h H - linear h H‖ ≤ (h*M)^2 := by
  have u := sweep_path hs h
  have e := path_error u (stationary k) hh (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [sweep_last,u.initial,sub_zero,mul_one,mul_zero,zero_add,one_pow] using e

variable (J : E →ₗᵢ[ℂ] F) {D : F →L[ℂ] F}

theorem sandwich_linear (h : ℝ) (D : F →L[ℂ] F) :
    sandwich J (linear h D) = linear h (sandwich J D) := by
  ext1 v
  apply ext_inner_left ℂ
  intro w
  rw [sandwich_right,linear,linear,add_apply,add_apply,smul_apply,smul_apply,
    inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
    sandwich_right,one_def,one_def,id_apply,id_apply,J.inner_map_map]

theorem postselect (hs : D.toLinearMap.IsSymmetric) (hh : 0 ≤ h) (k : ‖D‖ ≤ M)
    (ha : ‖sandwich J D-H‖ ≤ ξ) :
    ‖sandwich J (pulse h D) - linear h H‖ ≤ (h*M)^2 + h*ξ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (sandwich J (linear h D)) _).trans
  apply add_le_add ((sandwich_lipschitz J _ _).trans (pulse_error hs hh k))
  rw [sandwich_linear,linear,linear,add_sub_add_left_eq_sub,← smul_sub,
    norm_smul,phase_norm hh]
  exact mul_le_mul_of_nonneg_left ha hh

end KSVacuum.Simulation
