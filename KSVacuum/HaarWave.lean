import KSVacuum.HaarLinkChart
import KSVacuum.LinkBasis

/-!
# The Haar wave of a log-coordinate function

Divide by the square root of the normalized Jacobian on the patch,
then extend by zero. This gives the exact L² integral formula.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas

variable {d : ℝ} {f g : Color → ℂ}

def halfDensity (d : ℝ) (f : Color → ℂ) (p : SU2) :=
  (Real.sqrt (haarJac d (angle p)))⁻¹ • f (angle p)

def wrap (d : ℝ) (f : Color → ℂ) := (patch d).indicator (halfDensity d f)

theorem half_meas (d : ℝ) (hf : Measurable f) : Measurable (halfDensity d f) :=
  (((haarJac_smooth d 0).continuous.measurable.comp
    continuous_angle.measurable).sqrt.inv).smul (hf.comp continuous_angle.measurable)

theorem wrap_meas (d : ℝ) (hf : Measurable f) : Measurable (wrap d f) :=
  (half_meas d hf).indicator (open_patch d).measurableSet

namespace LinkBox
variable (h : LinkBox d)
include h

theorem wrapped_pair (f g : Color → ℂ) {x : Color} (hx : ‖x‖ < d) :
    (ENNReal.ofReal (haarJac d x)).toReal •
      ⟪halfDensity d f (rotate x),halfDensity d g (rotate x)⟫_ℂ = ⟪f x,g x⟫_ℂ := by
  have hp := h.jac_pos hx
  rw [ENNReal.toReal_ofReal hp.le,halfDensity,halfDensity,h.inverse x hx,
    ← algebraMap_smul ℂ (Real.sqrt (haarJac d x))⁻¹ (f x),
    ← algebraMap_smul ℂ (Real.sqrt (haarJac d x))⁻¹ (g x),
    RCLike.algebraMap_eq_ofReal,inner_smul_real_left,inner_smul_real_right,
    smul_smul,smul_smul]
  rw [show haarJac d x * (Real.sqrt (haarJac d x))⁻¹ * (Real.sqrt (haarJac d x))⁻¹ =
    1 by field_simp; rw [Real.sq_sqrt hp.le],one_smul]

theorem wrap_inner (hf : Measurable f) (hg : Measurable g) :
    (∫ p, ⟪wrap d f p,wrap d g p⟫_ℂ ∂linkHaar) =
      ∫ x in ball (0 : Color) d, ⟪f x,g x⟫_ℂ := by
  have e : (fun p => ⟪wrap d f p,wrap d g p⟫_ℂ) =
      (patch d).indicator (fun p => ⟪halfDensity d f p,halfDensity d g p⟫_ℂ) := by
    ext p
    by_cases k : p ∈ patch d <;> simp [wrap,k]
  have m : Measurable (fun p => ⟪halfDensity d f p,halfDensity d g p⟫_ℂ) :=
    (continuous_inner (𝕜 := ℂ)).measurable.comp
      ((half_meas d hf).prodMk (half_meas d hg))
  rw [e,integral_indicator (open_patch d).measurableSet,← h.haar.map_eq,
    integral_map h.haar.measurable.aemeasurable
      m.aestronglyMeasurable,
    linkMeasure,integral_withDensity_eq_integral_toReal_smul
      (by exact (haarJac_smooth d 0).continuous.measurable.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact h.wrapped_pair f g (mem_ball_zero_iff.mp hx)

theorem wrap_mem (hf : Measurable f)
    (hi : IntegrableOn (fun x => ‖f x‖^2) (ball (0 : Color) d)) :
    MemLp (wrap d f) 2 linkHaar := by
  rw [wrap,memLp_indicator_iff_restrict (open_patch d).measurableSet.nullMeasurableSet,
    memLp_two_iff_integrable_sq_norm (half_meas d hf).aestronglyMeasurable,
    ← h.haar.map_eq,integrable_map_measure (by have m := half_meas d hf; fun_prop) h.haar.measurable.aemeasurable]
  rw [linkMeasure,integrable_withDensity_iff_integrable_smul'
    (haarJac_smooth d 0).continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have ht := mem_ball_zero_iff.mp hx
  have hp := h.jac_pos ht
  simp only [Function.comp_apply,ENNReal.toReal_ofReal hp.le,halfDensity,h.inverse x ht,
    smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,inv_pow,Real.sq_sqrt hp.le]
  field_simp

end LinkBox
end KSVacuum.Atlas
