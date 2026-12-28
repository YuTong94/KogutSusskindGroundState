import KSVacuum.DirectionalMoment

/-!
# Integration in the angle variable
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
open scoped InnerProductSpace
namespace KSVacuum.Gaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Set
variable {f : E → ℂ}

abbrev arc := volume.restrict (Ioc (0:ℝ) (π/2))

theorem arc_mass : arc.real univ = π/2 := by
  simp [arc,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (show 0 ≤ π/2 by positivity)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem spin_cont : Continuous (fun v : (E × E) × ℝ => spin v.2 v.1) := by
  simp only [spin_apply]
  fun_prop

set_option maxHeartbeats 110000 in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem arc_bound (h : ContDiff ℝ 1 f) (u : E × E) :
    ‖f u.1 - f u.2‖^2 ≤ π/2 * ∫ t, directional f (spin t u) ∂arc := by
  let v := fun t => fderiv ℝ f (spin t u).1 (spin t u).2
  have w : Continuous (fun t => spin t u) := by simp only [spin_apply]; fun_prop
  have c : Continuous v := (h.continuous_fderiv_apply (by norm_num)).comp w
  have dv : ∀ t, HasDerivAt (fun a => f (spin a u).1) (v t) t :=
    fun t => ((h.differentiable (by norm_num) (spin t u).1).hasFDerivAt).comp_hasDerivAt t
      (spin_deriv u t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dv t)
    (c.intervalIntegrable (0:ℝ) (π/2))
  rw [intervalIntegral.integral_of_le (by positivity)] at e
  simp only [spin_apply,cos_zero,sin_zero,cos_pi_div_two,sin_pi_div_two,zero_smul,
    one_smul,zero_add,add_zero] at e
  have l : MemLp v 2 arc :=
    (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).2
      ((c.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have k := cauchy l (by rw [arc_mass]; positivity)
  rw [arc_mass,e,norm_sub_rev] at k
  exact k

theorem arc_int (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    Integrable (fun v : (E × E) × ℝ => directional f (spin v.2 v.1)) ((pair E).prod arc) := by
  have a := directional_int h k
  refine (integrable_prod_iff' ((directional_cont h).comp spin_cont).aestronglyMeasurable).2
    ⟨ae_of_all _ (fun t => (spin_law t).integrable_comp_of_integrable a),?_⟩
  have e (t : ℝ) : (∫ u, ‖directional f (spin t u)‖ ∂pair E) =
      ∫ u, ‖directional f u‖ ∂pair E := by
    rw [← integral_map (spin_law t).measurable.aemeasurable
      (f := fun u => ‖directional f u‖) (directional_cont h).norm.aestronglyMeasurable]
    rw [(spin_law t).map_eq]
  exact (integrable_const (∫ u, ‖directional f u‖ ∂pair E)).congr (ae_of_all _ fun t => (e t).symm)

end KSVacuum.Gaussian
