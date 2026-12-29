import KSVacuum.MicroEulerPrimitive

/-!
# The bounded antiderivative and the constant-path embedding over real or complex scalars
-/

noncomputable section
open MeasureTheory Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

def integralL : C(I,E) →L[𝕜] C(I,E) :=
  LinearMap.mkContinuous
    { toFun := primitive
      map_add' := fun f g => ContinuousMap.ext fun _ =>
        intervalIntegral.integral_add ((extend_cont f).intervalIntegrable _ _)
          ((extend_cont g).intervalIntegrable _ _)
      map_smul' := fun a f => ContinuousMap.ext fun _ =>
        intervalIntegral.integral_smul a (extend f) }
    1 (fun f => (primitive_norm f).trans_eq (one_mul _).symm)

def constantL : E →L[𝕜] C(I,E) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const I
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => (ContinuousMap.norm_le _ (by rw [one_mul]; exact norm_nonneg _)).mpr
      fun _ => le_of_eq (one_mul _).symm)

theorem integralL_apply (f : C(I,E)) : integralL 𝕜 f = primitive f := rfl

omit [NormedSpace ℝ E] [CompleteSpace E] [SMulCommClass ℝ 𝕜 E] in
theorem constantL_apply (x : E) (t : I) : constantL 𝕜 x t = x := rfl

omit [NormedSpace ℝ E] [CompleteSpace E] [SMulCommClass ℝ 𝕜 E] in
theorem constant_norm (x : E) : ‖constantL 𝕜 x‖ = ‖x‖ :=
  le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl)
    ((constantL 𝕜 x).norm_coe_le_norm 0)

omit [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] in
theorem primitive_sub (f g : C(I,E)) : primitive (f-g) = primitive f - primitive g :=
  map_sub (integralL ℝ) f g

omit [SMulCommClass ℝ 𝕜 E] in
theorem primitive_constant (x : E) (t : I) :
    primitive (constantL 𝕜 x) t = (t:ℝ) • x := by
  change (∫ _ in (0:ℝ)..(t:ℝ), x) = _
  rw [intervalIntegral.integral_const,sub_zero]

end KSVacuum.Physical.MicroEuler
