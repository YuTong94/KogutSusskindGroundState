import KSVacuum.FormDomain

/-!
# The magnetic and winding multiplication forms

The probability space contains one independent unit quaternion per
edge. The potential uses exactly the smoothed manuscript plan.
-/

noncomputable section
open MeasureTheory
open scoped Quaternion
namespace KSVacuum.Physical
open Haar

variable {N m : ℕ} (hn : 0 < N) (hm : 1 < m)

def mag (U : Config N) := 2*(N:ℝ)^2 * magnetic N (field hn U)

def pin (U : Config N) := pinN m hm N Smoothing.profile (field hn U)

theorem mag_bounds (U : Config N) : 0 ≤ mag hn U ∧ mag hn U ≤ 8*(N:ℝ)^4 := by
  obtain ⟨h,k⟩ := magnetic_bounds N (unitary hn U)
  unfold mag
  exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_left k (sq_nonneg (N:ℝ))]⟩

theorem pin_bounds (U : Config N) : 0 ≤ pin hn hm U ∧ pin hn hm U ≤ 16 :=
  (Plan.manuscript m hm N).2.pin_bounds _ (unitary hn U).ball

theorem mag_transform (g : Gauge N) (U : Config N) : mag hn (transform hn g U) = mag hn U := by
  rw [mag,mag,transform_field,magnetic_gauge _ (isFrame hn g) (unitary hn U)]

theorem pin_transform (g : Gauge N) (U : Config N) : pin hn hm (transform hn g U) = pin hn hm U := by
  unfold pin pinN
  rw [transform_field]
  exact Plan.pin_gauge _ _ (isFrame hn g) (frame_periodic hn g) _

theorem mag_measurable : Measurable (mag hn) := by
  have h : ∀ v, Measurable fun U => plaquette (field hn U) v := by
    intro v
    exact (((random hn) _ _).mul ((random hn) _ _)).mul
      ((continuous_star : Continuous (star : ℍ → ℍ)).measurable.comp
        (((random hn) _ _).mul ((random hn) _ _)))
  unfold mag
  simp only [magnetic_eq N (unitary hn _)]
  exact (Finset.measurable_fun_sum _ (fun _ _ => (((h _).sub_const 1).norm.pow_const 2))).const_mul _

theorem pin_measurable : Measurable (pin hn hm) := by
  have e {M L : ℕ} (r : Plan M L) {A : Config N → Links} (ha : Weak.RandomLinks A) :
      Weak.RandomLinks (fun U => r.reduce Smoothing.profile (A U)) := by
    induction r generalizing A with
    | done => exact ha
    | step s t ih => exact ih (ha.block s)
  have u := e (Plan.manuscript m hm N).2 (random hn)
  have k (i : Axis) := ((u.path 0 i (Plan.manuscript m hm N).1).sub_const 1).norm.pow_const 2
  exact ((k .x).add (k .y)).const_mul _

def expectation (f : Config N → ℝ) (v : Hilbert N) := ∫ U, f U * ‖v U‖^2 ∂law N

theorem integrable {f : Config N → ℝ} {B : ℝ} (hf : Measurable f)
    (hb : ∀ U, 0 ≤ f U ∧ f U ≤ B) (v : Hilbert N) :
    Integrable (fun U => f U * ‖v U‖^2) (law N) := by
  apply ((amplitude_integrable v).const_mul B).mono'
  · exact hf.aestronglyMeasurable.mul (amplitude_integrable v).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hb U).1 (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hb U).2 (sq_nonneg _)

theorem expectation_bounds {f : Config N → ℝ} {B : ℝ} (hf : Measurable f)
    (hb : ∀ U, 0 ≤ f U ∧ f U ≤ B) (v : Hilbert N) :
    0 ≤ expectation f v ∧ expectation f v ≤ B * ‖v‖^2 := by
  refine ⟨integral_nonneg (fun U => mul_nonneg (hb U).1 (sq_nonneg _)),?_⟩
  rw [← amplitude_mass v,← integral_const_mul]
  exact integral_mono (integrable hf hb v) ((amplitude_integrable v).const_mul B)
    (fun U => mul_le_mul_of_nonneg_right (hb U).2 (sq_nonneg _))

theorem magnetic_energy (v : Hilbert N) :
    0 ≤ expectation (mag hn) v ∧ expectation (mag hn) v ≤ 8*(N:ℝ)^4*‖v‖^2 :=
  expectation_bounds (mag_measurable hn) (mag_bounds hn) v

theorem pin_energy (v : Hilbert N) :
    0 ≤ expectation (pin hn hm) v ∧ expectation (pin hn hm) v ≤ 16*‖v‖^2 :=
  expectation_bounds (pin_measurable hn hm) (pin_bounds hn hm) v

end KSVacuum.Physical
