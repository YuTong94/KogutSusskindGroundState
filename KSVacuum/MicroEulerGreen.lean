import KSVacuum.MicroEulerLinear

/-!
# Derivative of the Dirichlet Green operator with its uniform norm bound
-/

noncomputable section
open MeasureTheory Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def correction (f : C(I,E)) := primitive f - constantL ℝ (primitive (primitive f) 1)

theorem correction_mean (f : C(I,E)) : primitive (correction f) 1 = 0 := by
  rw [correction,primitive_sub,_root_.sub_apply,primitive_constant,
    show ((1:I):ℝ) = 1 by rfl,one_smul,sub_self]

theorem correction_norm (f : C(I,E)) : ‖correction f‖ ≤ 2 * ‖f‖ := by
  rw [correction,two_mul]
  refine (norm_sub_le ..).trans (add_le_add (primitive_norm _) ?_)
  rw [constant_norm]
  exact ((primitive (primitive f)).norm_coe_le_norm _).trans
    ((primitive_norm _).trans (primitive_norm f))

theorem correction_sub (f g : C(I,E)) :
    correction (f-g) = correction f - correction g := by
  simp only [correction,primitive_sub,_root_.sub_apply,map_sub]
  abel

theorem correction_change (f g : C(I,E)) :
    ‖correction f - correction g‖ ≤ 2 * ‖f - g‖ := by
  rw [← correction_sub]
  exact correction_norm _

variable (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

def correctionL : C(I,E) →L[𝕜] C(I,E) :=
  integralL 𝕜 - (constantL 𝕜).comp ((ContinuousMap.evalCLM 𝕜 1).comp
    ((integralL 𝕜).comp (integralL 𝕜)))

theorem correctionL_apply (f : C(I,E)) : correctionL 𝕜 f = correction f := rfl

end KSVacuum.Physical.MicroEuler
