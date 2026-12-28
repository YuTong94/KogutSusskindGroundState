import KSVacuum.Joining

/-!
# Matching reconstruction labels

After fixing matching parents, the two band maps out of the label space
are common to the target and sources. The latter retain only labels of
strictly regular children. Domination need only hold on their support.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

theorem push_labels {I J B : Type*} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace B]
    {μ : Measure I} {ν : Measure J} [SFinite ν]
    {s t : Measure B} [SFinite t] {k : Measure (B × B)}
    {f : I → B} {g : J → B} (hf : Measurable f) (hg : Measurable g)
    {F : I → ℝ≥0∞} {G : J → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    {H : I × J → ℝ≥0∞} {d : ℝ≥0∞}
    (hs : s ≤ (μ.withDensity F).map f) (ht : t ≤ (ν.withDensity G).map g)
    (hk : ((μ.prod ν).withDensity H).map (Prod.map f g) ≤ k)
    (hd : ∀ᵐ z ∂μ.prod ν, F z.1 ≠ 0 → G z.2 ≠ 0 → d * (F z.1 * G z.2) ≤ H z) :
    d • s.prod t ≤ k := by
  have h := Measure.prod_mono hs ht
  rw [Measure.map_prod_map _ _ hf hg, prod_withDensity hF hG] at h
  refine le_trans ?_ hk
  have h₁ : d • s.prod t ≤ d • ((μ.prod ν).withDensity
      (fun z => F z.1 * G z.2)).map (Prod.map f g) := by
    intro A
    simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_right (h A) _
  apply h₁.trans
  rw [← Measure.map_smul _ (hf.prodMap hg).aemeasurable,
    ← withDensity_smul (f := fun z : I × J => F z.1 * G z.2) d ((hF.comp measurable_fst).mul (hG.comp measurable_snd))]
  apply Measure.map_mono _ (hf.prodMap hg)
  apply withDensity_mono
  filter_upwards [hd] with z hz
  by_cases h₁ : F z.1 = 0
  · simp [h₁]
  by_cases h₂ : G z.2 = 0
  · simp [h₂]
  exact hz h₁ h₂

/-- Log losses for the conditional first band, the marginal second band,
and retaining a regular child add. -/
theorem three_costs {F G f g p H D E L : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : exp (-D)*F ≤ f) (hg : exp (-E)*G ≤ g) (hp : exp (-L) ≤ p)
    (he : f*g*p ≤ H) :
    discount (D+E+L) * (ENNReal.ofReal F * ENNReal.ofReal G) ≤ ENNReal.ofReal H := by
  rw [discount, ← ENNReal.ofReal_mul hF, ← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [neg_add, neg_add, exp_add, exp_add]
  have hf' := (mul_nonneg (exp_pos _).le hF).trans hf
  have hg' := (mul_nonneg (exp_pos _).le hG).trans hg
  refine le_trans ?_ ((mul_le_mul (mul_le_mul hf hg (by positivity) hf') hp
    (exp_pos _).le (mul_nonneg hf' hg')).trans he)
  exact le_of_eq (by ring)

end KSVacuum.Bands
