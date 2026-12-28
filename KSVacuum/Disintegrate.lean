import Mathlib.Probability.Kernel.CondDistrib

/-!
# Iterating a comparison given matching parent bands

Disintegrate only the target field. Domination of the two band laws
ensures that this conditional distribution is supported on the correct
fiber for almost every source pair. Integrate the comparison for each
matching triple against that distribution. The measures can have unequal
total masses and no normalization factor is lost.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory
namespace KSVacuum.Bands

variable {T S B : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
  [MeasurableSpace S] [MeasurableSpace B] [MeasurableEq B]
  {μ : Measure T} [IsFiniteMeasure μ] {ν : Measure S}
  {f : T → B} {g : S → B} {P : Set T}

theorem fiber (hf : Measurable f) (hp : MeasurableSet P) (hr : ∀ᵐ t ∂μ, t ∈ P) :
    ∀ᵐ b ∂μ.map f, ∀ᵐ t ∂condDistrib id f μ b, f t = b ∧ t ∈ P := by
  have h : ∀ᵐ z ∂(μ.map f ⊗ₘ condDistrib id f μ), f z.2 = z.1 ∧ z.2 ∈ P := by
    rw [compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable]
    apply (ae_map_iff (hf.prodMk measurable_id).aemeasurable
      ((measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst).inter
        (measurable_snd hp))).2
    exact hr.mono (fun _ ht => ⟨rfl,ht⟩)
  exact Measure.ae_ae_of_ae_compProd h

omit [MeasurableEq B] in
theorem average (hf : Measurable f) {F : T → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ b, ∫⁻ t, F t ∂condDistrib id f μ b ∂μ.map f) = ∫⁻ t, F t ∂μ := by
  have h := Measure.lintegral_compProd (μ := μ.map f) (κ := condDistrib id f μ)
    (hF.comp (measurable_snd (α := B)))
  rw [compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable,
    lintegral_map (hF.comp measurable_snd) (hf.prodMk measurable_id)] at h
  exact h.symm

theorem integrate_triples {c d : ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hp : MeasurableSet P) (hr : ∀ᵐ t ∂μ, t ∈ P) (h : c • ν.map g ≤ μ.map f)
    {F : T → ℝ≥0∞} {G : S → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (hk : ∀ᵐ s ∂ν, ∀ t ∈ P, f t = g s → d * G s ≤ F t) :
    c*d * (∫⁻ s, G s ∂ν) ≤ ∫⁻ t, F t ∂μ := by
  by_cases hc : c = 0
  · simp [hc]
  let L (b : B) := ∫⁻ t, F t ∂condDistrib id f μ b
  have hL : Measurable L := hF.lintegral_kernel
  have he : ∀ᵐ b ∂ν.map g, ∀ᵐ t ∂condDistrib id f μ b, f t = b ∧ t ∈ P :=
    (Measure.ae_ennreal_smul_measure_iff hc).mp ((fiber hf hp hr).filter_mono (ae_mono h))
  have hq : ∀ᵐ s ∂ν, d * G s ≤ L (g s) := by
    filter_upwards [hk, ae_of_ae_map hg.aemeasurable he] with s hs hs'
    have hl := lintegral_mono_ae (f := fun _ => d * G s) (g := F)
      (hs'.mono (fun t ht => hs t ht.2 ht.1))
    simpa only [lintegral_const, measure_univ, mul_one] using hl
  have hl := lintegral_mono' h (le_refl L)
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hL hg] at hl
  rw [← average hf hF, mul_assoc, ← lintegral_const_mul d hG]
  exact (mul_le_mul_right (lintegral_mono_ae hq) c).trans hl

end KSVacuum.Bands
