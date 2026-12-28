import KSVacuum.NormalDensity

/-!
# Oscillation of the joint square-root density on a small box
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal InnerProductSpace
namespace KSVacuum.Initialization

variable {ι : Type} [Fintype ι]

open Real
variable [DecidableEq ι] {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
  {l u : ℝ} (h : Range T l u)

variable {R D δ : ℝ} {x y : EuclideanSpace ℝ ι}

theorem Range.sqrt_bound (z : EuclideanSpace ℝ ι) :
    √l * ‖h.factor.symm z‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,sq_sqrt h.pos.le]
  exact h.inverse_bound z

theorem Range.variation (hx : ‖x‖ ≤ 2*R) (hy : ‖y‖ ≤ 2*R)
    (hd : ‖x-y‖ ≤ D) (hc : D*R ≤ l*δ) :
    (1 - δ) * h.amplitude y ≤ h.amplitude x := by
  have d := (h.sqrt_bound (x-y)).trans hd
  rw [map_sub] at d
  have t := mul_le_mul_of_nonneg_left (norm_sub_norm_le (h.factor.symm x) (h.factor.symm y))
    (sqrt_nonneg l)
  have a := (h.sqrt_bound x).trans hx
  have b := (h.sqrt_bound y).trans hy
  have s : √l * (‖h.factor.symm x‖ + ‖h.factor.symm y‖) ≤ 4*R := by linarith
  have k := mul_le_mul (t.trans d) s (by positivity) ((by positivity : 0 ≤ √l*‖h.factor.symm x-h.factor.symm y‖).trans d)
  have z := (mul_le_mul_iff_right₀ h.pos).mp
    (show l*(‖h.factor.symm x‖^2-‖h.factor.symm y‖^2) ≤ l*(4*δ) from by
      rw [mul_mul_mul_comm,← sq,sq_sqrt h.pos.le] at k
      linarith)
  let w := -‖h.factor.symm x‖^2/4 - -‖h.factor.symm y‖^2/4
  have p : 1-δ ≤ exp w := (show 1-δ ≤ w+1 by unfold w; linarith).trans (add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right p (h.amplitude_pos y).le).trans_eq ?_
  rw [amplitude,amplitude,mul_left_comm,← exp_add,show w + -‖h.factor.symm y‖^2/4 =
    -‖h.factor.symm x‖^2/4 by unfold w; ring]

theorem Range.mass {B : Set (EuclideanSpace ℝ ι)} (hm : MeasurableSet B) :
    (normal T).real B = ∫ z in B, h.amplitude z ^ 2 := by
  rw [Measure.real,h.density,withDensity_apply _ hm,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg _)
      (h.continuous.pow 2).aestronglyMeasurable]

theorem Range.square_integrable : Integrable (fun x => h.amplitude x ^ 2) := by
  have m := (h.continuous.pow 2).aestronglyMeasurable (μ := volume)
  have t := measure_lt_top (normal T) Set.univ
  rw [h.density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at t
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr t |>
    fun k => ⟨m,k⟩

end KSVacuum.Initialization
