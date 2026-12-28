import KSVacuum.NeumannSections

/-!
# Measure comparison from the marginal log ratio on the pin box
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

variable (p : I → Prop) [DecidablePred p]

open ProbabilityTheory Bands
open scoped ENNReal ProbabilityTheory
variable [Fintype I] {B : Box I} {U W : Fn I} {D : ℝ}

omit [DecidablePred p] in
theorem of_log_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : |log (y/x)| ≤ D) :
    discount D * ENNReal.ofReal y ≤ ENNReal.ofReal x := by
  have h := exp_le_exp.mpr ((le_abs_self (log (y/x))).trans k)
  rw [exp_log (div_pos hy hx)] at h
  rw [discount, ← ENNReal.ofReal_mul (exp_pos _).le, exp_neg]
  exact ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ (exp_pos _)).mpr ((div_le_iff₀ hx).mp h))

theorem Box.dominate (b : ∀ x ∈ (B.part p).carrier,
    |log (B.marginalDensity p W x / B.marginalDensity p U x)| ≤ D) :
    discount D • (B.law W).map (project p) ≤ (B.law U).map (project p) := by
  rw [B.marginal_law p W, B.marginal_law p U,
    ← withDensity_smul _ (B.marginalDensity p W).continuous.measurable.ennreal_ofReal]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (show MeasurableSet (B.part p).carrier from measurableSet_Icc)]
    with x hx
  exact of_log_bound (B.marginal_pos p U x) (B.marginal_pos p W x) (b x hx)

variable (q : Free p → Prop) [DecidablePred q]

omit [DecidablePred q] in
theorem Box.integrate_source
    {Z : Fn (Free p)}
    (dom : ∀ x ∈ (B.part p).carrier, discount D •
      (B.given p W x).map (project q) ≤ ((B.rest p).law Z).map (project q)) :
    discount D • (B.law W).map (left p q) ≤ ((B.rest p).law Z).map (project q) := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply (left_measurable p q) hA,
    B.by_samples p W ((left_measurable p q) hA),
    ← lintegral_const_mul' _ _ (show discount D ≠ ∞ from ENNReal.ofReal_ne_top)]
  have e : (∫⁻ _z, ((B.rest p).law Z).map (project q) A ∂B.law W) =
      ((B.rest p).law Z).map (project q) A := by simp
  apply le_trans _ e.le
  apply lintegral_mono_ae
  filter_upwards [B.mem W] with z hz
  have k := dom (project p z) (project_mem p hz) A
  rw [smul_apply, smul_eq_mul, Measure.map_apply (project_measurable q) hA] at k
  have f : join p (project p z) ⁻¹' (left p q ⁻¹' A) = project q ⁻¹' A := by
    ext v
    simp [left]
  rw [Box.sectionMass, f]
  exact k

end KSVacuum.Neumann
