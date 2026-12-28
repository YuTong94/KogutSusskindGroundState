import KSVacuum.SamplerError

/-!
# Exact joint law of a finite sequence of digit transitions
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal InnerProductSpace Classical
namespace KSVacuum.Initialization

namespace Law
variable {α β : Type} [Fintype α] [Fintype β]

def point (a : α) : Law α where
  mass b := if b = a then 1 else 0
  pos _ := by split <;> norm_num
  total := by simp

def mix (p : Law α) (q : α → Law β) : Law β where
  mass b := ∑ a, p.mass a * (q a).mass b
  pos _ := sum_nonneg (fun a _ => mul_nonneg (p.pos _) ((q a).pos _))
  total := by rw [sum_comm]; simp [← mul_sum,Law.total]

theorem point_test (a : α) (f : α → ℝ) : (point a).test f = f a := by simp [test,point]

theorem mix_test (p : Law α) (q : α → Law β) (f : β → ℝ) :
    (p.mix q).test f = p.test (fun a => (q a).test f) := by
  simp only [test,mix,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

variable [MeasurableSpace α] [MeasurableSingletonClass α] {Ω : Type}
  [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def image (g : Ω → α) (hg : Measurable g) : Law α where
  mass a := (μ.map g).real {a}
  pos _ := measureReal_nonneg
  total := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hg.aemeasurable).mpr inferInstance
    simp

theorem image_test (g : Ω → α) (hg : Measurable g) (f : α → ℝ) (hf : ∀ b, |f b| ≤ 1) :
    (image μ g hg).test f = ∫ x, f (g x) ∂μ := by
  have m : Measurable f := measurable_of_finite _
  have h : Integrable f (μ.map g) := Integrable.of_bound
    m.aestronglyMeasurable 1 (ae_of_all _ (by simpa only [Real.norm_eq_abs] using hf))
  rw [← integral_map hg.aemeasurable m.aestronglyMeasurable,integral_fintype h]
  rfl

end Law
namespace Cells

variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} {l u w δ : ℝ}
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] (c : Cells β w)
  (h : Range T l u) (r : Law β → Law β)

def joint : List ι → Law (ι → β)
  | [] => Law.point (fun _ => c.blank)
  | i :: js => (joint js).mix fun p =>
    (r (c.digitLaw ⟪predict h js.toFinset i,c.decoded js.toFinset p⟫_ℝ
      (noise h js.toFinset i))).mix fun b => Law.point (Function.update p i b)

theorem joint_test (js : List ι) (f : (ι → β) → ℝ) :
    (c.joint h r js).test f = c.sample h r js f := by
  induction js generalizing f with
  | nil => exact Law.point_test _ _
  | cons i js ih =>
    rw [joint,Law.mix_test,ih,sample]
    simp only [Law.mix_test,Law.point_test,step]

def rounded (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) : Law (ι → β) :=
  Law.image (normal T) (fun x i => c.digit (x i)) (Measurable.of_eval fun i =>
    c.label.comp (by fun_prop : Measurable (fun x : EuclideanSpace ℝ ι => x i)))

theorem joint_error (hδ : 0 ≤ δ) (hr : ∀ p, (r p).error p ≤ δ)
    {f : (ι → β) → ℝ} (h1 : ∀ p, |f p| ≤ 1) (hf : ∀ p, ¬ c.good p → f p = 0) :
    |(c.joint h r (univ.toList : List ι)).test f - (c.rounded T).test f| ≤
      Fintype.card ι * cost (Fintype.card ι) l u w δ := by
  rw [joint_test,rounded,Law.image_test _ _ _ _ h1]
  exact c.sample_all h r hδ hr h1 hf

end Cells
end KSVacuum.Initialization
