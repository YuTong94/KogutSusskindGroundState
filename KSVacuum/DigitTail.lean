import KSVacuum.RootAmplitudes

/-!
# Loss outside the residual coordinate grid
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal InnerProductSpace Classical
namespace KSVacuum.Initialization

variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} {l u w δ : ℝ}

theorem second_moment (v : ℝ≥0) : ∫ z, z^2 ∂gaussianReal 0 v = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at h
  simpa only [sub_zero] using h

theorem Range.coord_energy (h : Range T l u) (i : ι) :
    Integrable (fun x => x.ofLp i ^ 2) (normal T) ∧
    (∫ x, x.ofLp i ^ 2 ∂normal T) ≤ u := by
  let e := EuclideanSpace.basisFun ι ℝ i
  let v := (⟪e,T e⟫_ℝ).toNNReal
  have k : MeasurePreserving (fun z => z.ofLp i) (normal T) (gaussianReal 0 v) := by
    have t := h.marginal e
    rw [show (fun z => ⟪e,z⟫_ℝ) = fun z => z.ofLp i by
      ext z
      exact EuclideanSpace.basisFun_inner ι ℝ z i] at t
    exact t
  have a : Integrable (fun y : ℝ => y^2) (gaussianReal 0 v) := IsGaussian.memLp_two_id.integrable_sq
  rw [← k.map_eq] at a
  refine ⟨(integrable_map_measure a.aestronglyMeasurable k.measurable.aemeasurable).mp a,?_⟩
  have q := integral_map (μ := normal T) k.measurable.aemeasurable
    (f := fun z => z^2) (by fun_prop)
  rw [k.map_eq,second_moment] at q
  rw [← q]
  unfold v
  rw [Real.coe_toNNReal _ (h.nonneg _)]
  exact (h.upper e).trans_eq (by rw [show ‖e‖ = 1 from (EuclideanSpace.basisFun ι ℝ).norm_eq_one _,
    one_pow,mul_one])

theorem Range.energy (h : Range T l u) :
    Integrable (fun x => ‖x‖^2) (normal T) ∧
    (∫ x, ‖x‖^2 ∂normal T) ≤ Fintype.card ι * u := by
  have p := fun i (_ : i ∈ (univ : Finset ι)) => (h.coord_energy i).1
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  refine ⟨integrable_finsetSum _ p,?_⟩
  rw [integral_finsetSum _ p]
  exact (sum_le_card_nsmul _ _ u (fun i _ => (h.coord_energy i).2)).trans_eq (by simp)

namespace Cells
variable [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] (c : Cells β w)
  (h : Range T l u) (r : Law β → Law β)

include h in
theorem tail_loss {R : ℝ} (hp : 0 < R) (hR : ∀ x : ℝ, |x| < R → c.ok (c.digit x)) :
    (c.rounded T).lost c.good ≤ Fintype.card ι * u / R^2 := by
  let f : (ι → β) → ℝ := fun p => if c.good p then 0 else 1
  have h1 : ∀ p, |f p| ≤ 1 := by intro p; unfold f; split <;> norm_num
  change (c.rounded T).test f ≤ _
  rw [rounded,Law.image_test _ _ _ _ h1]
  apply (le_div_iff₀' (sq_pos_of_pos hp)).mpr
  rw [← integral_const_mul]
  have ms : Measurable (fun x : EuclideanSpace ℝ ι => f (fun i => c.digit (x i))) :=
    (measurable_of_finite f).comp (Measurable.of_eval fun i =>
      c.label.comp (by fun_prop : Measurable (fun x : EuclideanSpace ℝ ι => x i)))
  have it := Integrable.of_bound (μ := normal T) ms.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact h1 _)
  refine (integral_mono (it.const_mul (R^2)) h.energy.1 ?_).trans h.energy.2
  intro x
  dsimp only [f]
  split
  · simp
  · rename_i hx
    unfold good at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    have hd := le_of_not_gt (mt (hR _) hi)
    rw [mul_one]
    exact pow_le_pow_left₀ hp.le (hd.trans (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x i)) _

theorem sample_vector {R : ℝ} (hp : 0 < R) (hR : ∀ x : ℝ, |x| < R → c.ok (c.digit x))
    (hδ : 0 ≤ δ) (hr : ∀ p, (r p).error p ≤ δ) :
    ‖(c.joint h r (univ.toList : List ι)).kept c.good - (c.rounded T).amp‖^2 ≤
      Fintype.card ι * cost (Fintype.card ι) l u w δ + Fintype.card ι * u / R^2 :=
  (Law.vector_error _ _ _ (fun _ h1 hf => c.joint_error h r hδ hr h1 hf)).trans
    (add_le_add_right (c.tail_loss h hp hR) _)

end Cells
end KSVacuum.Initialization
