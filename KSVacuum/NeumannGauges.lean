import KSVacuum.NeumannRead

/-!
# Adjoining the independent internal gauges
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann


open ProbabilityTheory Bands
open scoped ENNReal ProbabilityTheory
variable {X Y Z T U V : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V]
  {f : X × Z → T} {g : Y × V → U} (ρ : Measure Z) (σ : Measure V)
  [SFinite ρ] [SFinite σ]

instance (f : X × Z → T) : IsSFiniteKernel (gaugeRead ρ f) := by
  unfold gaugeRead
  infer_instance

theorem gaugeRead_apply (hf : Measurable f) (x : X) :
    gaugeRead ρ f x = ρ.map (fun z => f (x,z)) := by
  rw [gaugeRead, Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hf (show Measurable (Prod.mk x : Z → X × Z) by fun_prop)]
  rfl

theorem gaugeRead_law (hf : Measurable f) (μ : Measure X) [SFinite μ] :
    gaugeRead ρ f ∘ₘ μ = (μ.prod ρ).map f := by
  rw [← Measure.compProd_const, Measure.compProd_eq_comp_prod, Measure.map_comp _ _ hf]
  rfl

def readPair (f : X × Z → T) (g : Y × V → U) (t : (X × Y) × (Z × V)) :=
  (f (t.1.1,t.2.1),g (t.1.2,t.2.2))

theorem readPair_measurable (hf : Measurable f) (hg : Measurable g) : Measurable (readPair f g) :=
  (hf.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    (hg.comp (measurable_fst.snd.prodMk measurable_snd.snd))

theorem parallel_gauges (hf : Measurable f) (hg : Measurable g) :
    gaugeRead ρ f ∥ₖ gaugeRead σ g = gaugeRead (ρ.prod σ) (readPair f g) := by
  ext1 z
  rw [Kernel.parallelComp_apply, gaugeRead_apply ρ hf, gaugeRead_apply σ hg,
    gaugeRead_apply _ (readPair_measurable hf hg)]
  exact Measure.map_prod_map ρ σ (f := fun w => f (z.1,w)) (g := fun v => g (z.2,v))
    (by fun_prop) (by fun_prop)

theorem with_gauges {μ : Measure X} {ν : Measure Y} {τ : Measure (X × Y)}
    [SFinite μ] [SFinite ν] [SFinite τ] {D : ℝ}
    (h : discount D • μ.prod ν ≤ τ) (hf : Measurable f) (hg : Measurable g) :
    discount D • (((μ.prod ρ).map f).prod ((ν.prod σ).map g)) ≤
      (τ.prod (ρ.prod σ)).map (readPair f g) := by
  have e := independent_readout (gaugeRead ρ f) (gaugeRead σ g) h
  rw [parallel_gauges _ _ hf hg, gaugeRead_law ρ hf, gaugeRead_law σ hg,
    gaugeRead_law _ (readPair_measurable hf hg)] at e
  exact e

end KSVacuum.Neumann
