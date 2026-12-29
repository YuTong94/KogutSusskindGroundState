import KSVacuum.RegularUpperHolderBorel

/-!
# Bounded Borel marks under finite products and conditional integration
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

structure BoundedMark {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  bounded : ∃ C : ℝ, ∀ x, f x ≤ C

namespace BoundedMark

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {f : X → ℝ} {g : Y → ℝ}

theorem one : BoundedMark (fun _ : X => 1) :=
  ⟨measurable_const,fun _ => zero_le_one,1,fun _ => le_rfl⟩

theorem of_indicator {s : Set X} (h : MeasurableSet s) :
    BoundedMark (s.indicator fun _ => 1) := by
  refine ⟨measurable_const.indicator h,?_,1,?_⟩
  all_goals
    intro x
    by_cases e : x ∈ s <;> simp [e]

theorem comp (h : BoundedMark f) {u : Y → X} (w : Measurable u) :
    BoundedMark (fun y => f (u y)) := by
  obtain ⟨C,b⟩ := h.bounded
  exact ⟨h.measurable.comp w,fun _ => h.nonneg _,C,fun _ => b _⟩

theorem mul {q : X → ℝ} (h : BoundedMark f) (p : BoundedMark q) :
    BoundedMark (fun x => f x * q x) := by
  obtain ⟨C,b⟩ := h.bounded
  obtain ⟨D,d⟩ := p.bounded
  exact ⟨h.measurable.mul p.measurable,fun _ => mul_nonneg (h.nonneg _) (p.nonneg _),
    C*D,fun x => mul_le_mul (b x) (d x) (p.nonneg x) ((h.nonneg x).trans (b x))⟩

theorem product {I : Type} [Fintype I] {F : I → X → ℝ} (h : ∀ i, BoundedMark (F i)) :
    BoundedMark (fun x => ∏ i, F i x) := by
  choose C b using fun i => (h i).bounded
  exact ⟨Finset.measurable_fun_prod _ fun _ _ => (h _).measurable,
    fun x => prod_nonneg fun _ _ => (h _).nonneg x,∏ i, C i,
    fun x => prod_le_prod₀ (fun _ _ => (h _).nonneg x) (fun _ _ => b _ x)⟩

theorem integrable (h : BoundedMark f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C,b⟩ := h.bounded
  apply Integrable.of_bound h.measurable.aestronglyMeasurable C
  filter_upwards with x
  rw [Real.norm_of_nonneg (h.nonneg x)]
  exact b x

theorem average {F : X → Y → ℝ} (h : BoundedMark (uncurry F))
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    BoundedMark (fun x => ∫ y, F x y ∂ν) := by
  refine ⟨h.measurable.stronglyMeasurable.integral_prod_right.measurable,
    fun x => integral_nonneg (fun y => h.nonneg (x,y)),?_⟩
  obtain ⟨C,b⟩ := h.bounded
  refine ⟨C,fun x => ?_⟩
  have e : BoundedMark (F x) := h.comp (measurable_const.prodMk measurable_id)
  simpa using integral_mono (e.integrable ν) (integrable_const C) (fun y => b (x,y))

end BoundedMark

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
