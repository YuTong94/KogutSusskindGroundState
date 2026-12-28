import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# From domination on rectangles to almost-everywhere domination

Use a countable family dense in measure in the second variable. This
avoids intersecting an uncountable family of full-measure sets. Once the
first variable is fixed, absolute continuity of the integral removes the
restriction to that family.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped symmDiff Topology
namespace KSVacuum.Transfer
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem tendsto_dense_integral {f : Ω → ℝ} (hf : Integrable f μ)
    {s : Set Ω} (hs : MeasurableSet s) {a : ℕ → Set Ω} (ha : ∀ i, MeasurableSet (a i))
    (h : Tendsto (fun i => μ (s ∆ a i)) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x in a i, f x ∂μ) atTop (𝓝 (∫ x in s, f x ∂μ)) := by
  have h1 : Tendsto (μ ∘ (fun i => s \ a i)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    intro i
    exact measure_mono (by rw [symmDiff_def]; exact subset_union_left)
  have h2 : Tendsto (μ ∘ (fun i => a i \ s)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    intro i
    exact measure_mono (by rw [symmDiff_def]; exact subset_union_right)
  have he := ((tendsto_const_nhds (x := ∫ x in s, f x ∂μ)).sub
    (hf.tendsto_setIntegral_nhds_zero h1)).add (hf.tendsto_setIntegral_nhds_zero h2)
  rw [sub_zero, add_zero] at he
  apply he.congr'
  refine Eventually.of_forall fun i => ?_
  have h₁ := setIntegral_sdiff ((ha i).inter hs) hf.integrableOn (inter_subset_right)
  have h₂ := setIntegral_sdiff (hs.inter (ha i)) hf.integrableOn (inter_subset_right)
  rw [sdiff_inter_self_eq_sdiff, inter_comm] at h₁
  rw [sdiff_inter_self_eq_sdiff] at h₂
  dsimp only
  linarith

theorem ae_le_of_dense {f g : Ω → ℝ} {𝒜 : Set (Set Ω)} (hd : μ.MeasureDense 𝒜)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ s ∈ 𝒜, (∫ x in s, f x ∂μ) ≤ ∫ x in s, g x ∂μ) :
    f ≤ᵐ[μ] g := by
  apply ae_le_of_forall_setIntegral_le hf hg
  intro s hs hs'
  choose a ha hb using fun i : ℕ => hd.approx s hs hs'.ne (1/((i:ℝ)+1)) (by positivity)
  have he := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [ENNReal.ofReal_zero] at he
  have hm : Tendsto (fun i => μ (s ∆ a i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => zero_le) (fun i => (hb i).le)
  have hk (i : ℕ) := hd.measurable _ (ha i)
  exact le_of_tendsto_of_tendsto (tendsto_dense_integral hf hs hk hm)
    (tendsto_dense_integral hg hs hk hm) (Eventually.of_forall fun i => h _ (ha i))

theorem rectangle_ae [MeasureTheory.IsSeparable μ] {f g : Ω → Ω → ℝ}
    (hf : ∀ x, Integrable (f x) μ) (hg : ∀ x, Integrable (g x) μ)
    (hi : ∀ B, MeasurableSet B → Integrable (fun x => ∫ y in B, f x y ∂μ) μ)
    (hj : ∀ B, MeasurableSet B → Integrable (fun x => ∫ y in B, g x y ∂μ) μ)
    (h : ∀ A B, MeasurableSet A → MeasurableSet B →
      (∫ x in A, ∫ y in B, f x y ∂μ ∂μ) ≤ ∫ x in A, ∫ y in B, g x y ∂μ ∂μ) :
    ∀ᵐ x ∂μ, f x ≤ᵐ[μ] g x := by
  obtain ⟨𝒜,hc,hd⟩ := exists_countable_measureDense μ
  have e : ∀ᵐ x ∂μ, ∀ B ∈ 𝒜, (∫ y in B, f x y ∂μ) ≤ ∫ y in B, g x y ∂μ := by
    rw [ae_ball_iff hc]
    intro B hB
    have hb := hd.measurable _ hB
    exact ae_le_of_forall_setIntegral_le (hi B hb) (hj B hb) (fun A hA _ => h A B hA hb)
  exact e.mono (fun x hx => ae_le_of_dense hd (hf x) (hg x) hx)

end KSVacuum.Transfer
