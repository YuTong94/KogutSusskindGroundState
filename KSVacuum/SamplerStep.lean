import KSVacuum.Sampler

/-!
# Comparison of the exact and rounded conditional transitions
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal InnerProductSpace
namespace KSVacuum.Initialization.Cells

variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} {l u w δ : ℝ}
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] (c : Cells β w)
  (h : Range T l u) (r : Law β → Law β)

variable {s : Finset ι} {i : ι} {f : (ι → β) → ℝ}

theorem step_bound (hδ : 0 ≤ δ) (hr : ∀ p, (r p).error p ≤ δ)
    (hi : i ∉ s) (hf : c.supported (insert i s) f) (x : EuclideanSpace ℝ ι) :
    |c.step h r s i (c.read s x) f -
      ∫ y, f (Function.update (c.read s x) i (c.digit y))
        ∂gaussianReal ⟪predict h s i,x⟫_ℝ (noise h s i)| ≤ cost (Fintype.card ι) l u w δ := by
  have hp := h.pos
  have hw := c.width
  by_cases hg : c.good (c.read s x)
  · have hl := noise_lower h hi
    have hv : noise h s i ≠ 0 := by exact_mod_cast (h.pos.trans_le hl).ne'
    apply (c.one_digit hv (hr _) (fun b => f (Function.update (c.read s x) i b))
      (fun _ => hf.1 _)).trans
    unfold cost
    gcongr
    exact c.predict_error h hi x hg
  · unfold good at hg
    push Not at hg
    obtain ⟨j,hj⟩ := hg
    have hj' : j ∈ s := by
      by_contra ht
      exact hj (by simpa [read,ht] using c.base)
    have n : j ≠ i := by rintro rfl; contradiction
    have zero (b : β) : f (Function.update (c.read s x) i b) = 0 :=
      hf.2 _ j (mem_insert_of_mem hj') (by simpa [n] using hj)
    simp only [step,Law.test,zero,mul_zero,sum_const_zero,integral_zero,sub_zero,abs_zero]
    unfold cost
    positivity

omit [Fintype β] [MeasurableSingletonClass β] in
theorem update_read (s : Finset ι) (i : ι) (x : EuclideanSpace ℝ ι) :
    Function.update (c.read s ((previous s).orthogonalProjectionOnto x).val) i
      (c.digit ⟪EuclideanSpace.basisFun ι ℝ i,x⟫_ℝ) = c.read (insert i s) x := by
  rw [EuclideanSpace.basisFun_inner,c.read_proj,c.read_insert]

theorem step_integral (hδ : 0 ≤ δ) (hr : ∀ p, (r p).error p ≤ δ)
    (hi : i ∉ s) (hf : c.supported (insert i s) f) :
    |(∫ x, c.step h r s i (c.read s x) f ∂normal T) -
      ∫ x, f (c.read (insert i s) x) ∂normal T| ≤ cost (Fintype.card ι) l u w δ := by
  let G := fun z : previous s × ℝ =>
    f (Function.update (c.read s z.1.val) i (c.digit z.2))
  have mG : Measurable G := by
    let U := fun z : (ι → β) × β => f (Function.update z.1 i z.2)
    exact (measurable_of_finite U).comp (((c.measurable_read s).comp
      (measurable_subtypeVal.comp measurable_fst)).prodMk (c.label.comp measurable_snd))
  have k := (predictor h s i).integral h G mG (fun _ => hf.1 _)
  simp only [G,c.update_read] at k
  simp only [c.read_proj] at k
  have mb := (measurable_of_finite (fun p => c.step h r s i p f)).comp (c.measurable_read s)
  have ib : Integrable (fun x => c.step h r s i (c.read s x) f) (normal T) :=
    Integrable.of_bound mb.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact (c.step_supported h r hi hf).1 _)
  rw [k.1,← integral_sub ib k.2,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := cost (Fintype.card ι) l u w δ) (ae_of_all _ fun x => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact c.step_bound h r hδ hr hi hf x
  · simp

end KSVacuum.Initialization.Cells
