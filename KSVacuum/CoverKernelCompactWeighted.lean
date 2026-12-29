import KSVacuum.CoverKernelCompactStage
import KSVacuum.BoundedChange

/-!
# Transport of a pathwise action through an exact recording map
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open Set
namespace GridRun

variable {P F Ω : Type} [MeasurableSpace P] [MeasurableSpace F] [MeasurableSpace Ω]
  {μ : Measure P} {η : Measure F} {ν : Measure Ω} {r : P → F} {g : F → P}
  {C E : ℝ} {A : P → ℝ} {e : F → Ω}

/-- A positive exponential density makes the recorded action descend to the field
itself. No pointwise inverse on arbitrary auxiliary paths is assumed. -/
theorem descend_change (mr : Measurable r) (mg : Measurable g) (a : ∀ x, r (g x) = x)
    (w : MeasurePreserving e η ν) (mA : Measurable A)
    (b : ∀ᵐ q ∂μ, |A q| ≤ E)
    (h : μ.withDensity (fun q => ENNReal.ofReal (exp (C-A q))) = η.map g) :
    ∃ d : Bands.Change (μ.map r) ν C E, d.decode = e := by
  let f : P → ℝ≥0∞ := fun q => ENNReal.ofReal (exp (C-A q))
  have mf : Measurable f := (measurable_const.sub mA).exp.ennreal_ofReal
  have nz : ∀ᵐ q ∂μ, f q ≠ 0 :=
    Filter.Eventually.of_forall fun q => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have inv : ∀ᵐ q ∂μ, A (g (r q)) = A q := by
    apply (withDensity_absolutelyContinuous' mf.aemeasurable nz).ae_le
    change ∀ᵐ q ∂μ.withDensity (fun q => ENNReal.ofReal (exp (C-A q))), A (g (r q)) = A q
    rw [h]
    apply (ae_map_iff mg.aemeasurable (measurableSet_eq_fun ((mA.comp mg).comp mr) mA)).mpr
    exact Filter.Eventually.of_forall fun x => congrArg A (congrArg g (a x))
  refine ⟨⟨e,A ∘ g,mA.comp mg,?_,?_⟩,rfl⟩
  · apply (ae_map_iff mr.aemeasurable
      (measurableSet_le (continuous_abs.measurable.comp (mA.comp mg)) measurable_const)).mpr
    filter_upwards [b,inv] with q hq eq
    exact (congrArg (fun z : ℝ => |z|) eq).le.trans hq
  have k : (μ.map r).withDensity (f ∘ g) = (μ.withDensity f).map r := by
    ext S hS
    rw [withDensity_apply _ hS,Measure.map_apply mr hS,withDensity_apply _ (mr hS),
      ← lintegral_indicator hS,lintegral_map ((mf.comp mg).indicator hS) mr,
      ← lintegral_indicator (mr hS)]
    apply lintegral_congr_ae
    filter_upwards [inv] with q eq
    by_cases hq : r q ∈ S <;> simp [hq,f,eq]
  change MeasurePreserving e ((μ.map r).withDensity (f ∘ g)) ν
  change μ.withDensity f = η.map g at h
  have idr : r ∘ g = id := funext a
  rw [k,h,Measure.map_map mr mg,idr,Measure.map_id]
  exact w

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
