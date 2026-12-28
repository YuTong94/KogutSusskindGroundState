import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Independent Haar variables after changes of frame

No determinant is introduced by these changes, even when the frames
at both ends depend on all the other variables held fixed. The result
applies to the non-tree spatial links and to the non-root time links.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace KSVacuum.Haar

theorem fiber {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {ν : Measure E} [SFinite ν] {F : Ω → E → E}
    (h : Measurable (fun p : Ω × E => F p.1 p.2))
    (hf : ∀ w, MeasurePreserving (F w) ν ν) :
    MeasurePreserving (fun p : Ω × E => (p.1,F p.1 p.2)) (μ.prod ν) (μ.prod ν) := by
  have hm := measurable_fst.prodMk h
  refine ⟨hm,?_⟩
  ext s hs
  rw [map_apply hm hs,prod_apply (hm hs),prod_apply hs]
  apply lintegral_congr
  intro w
  exact (hf w).measure_preimage ((measurable_const.prodMk measurable_id hs).nullMeasurableSet)

variable {G Ω ι : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G]
  [MeasurableSpace Ω] {μ : Measure Ω}
  (ν : Measure G) [IsProbabilityMeasure ν] [IsMulLeftInvariant ν]

theorem left {g : Ω → G} (hg : Measurable g) :
    MeasurePreserving (fun p : Ω × G => (p.1,g p.1 * p.2)) (μ.prod ν) (μ.prod ν) :=
  fiber (F := fun w z => g w * z) ((hg.comp measurable_fst).mul measurable_snd)
    (fun w => measurePreserving_mul_left ν (g w))

theorem closure [IsProbabilityMeasure μ] {g : Ω → G} (hg : Measurable g) :
    MeasurePreserving (fun p : Ω × G => g p.1 * p.2) (μ.prod ν) ν :=
  measurePreserving_snd.comp (left ν hg)

abbrev product (ν : Measure G) (ι : Type*) [Fintype ι] :=
  Measure.pi (fun _ : ι => ν)

variable [IsMulRightInvariant ν] [Fintype ι]

def reframe (g h y : ι → G) : ι → G := fun i => g i * y i * (h i)⁻¹

theorem reframe_preserves (g h : ι → G) :
    MeasurePreserving (reframe g h) (product ν ι) (product ν ι) :=
  measurePreserving_pi (fun _ => ν) (fun _ => ν)
    (fun i => (measurePreserving_mul_right ν (h i)⁻¹).comp (measurePreserving_mul_left ν (g i)))

theorem dependent_frames [MeasurableInv G] {g h : Ω → ι → G} (hg : Measurable g) (hh : Measurable h) :
    MeasurePreserving (fun p : Ω × (ι → G) => (p.1,reframe (g p.1) (h p.1) p.2))
      (μ.prod (product ν ι)) (μ.prod (product ν ι)) := by
  apply fiber (F := fun w => reframe (g w) (h w)) _ (fun w => reframe_preserves ν (g w) (h w))
  apply Measurable.of_eval
  intro i
  exact (((measurable_pi_apply i).comp (hg.comp measurable_fst)).mul
    ((measurable_pi_apply i).comp measurable_snd)).mul
    ((measurable_pi_apply i).comp (hh.comp measurable_fst)).inv

end KSVacuum.Haar
