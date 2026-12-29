import KSVacuum.CoverKernelFineLayout
import KSVacuum.CoverKernelFineChain

/-!
# Exact change of density from a grouped path to a product over all times
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical
open scoped ENNReal

theorem weighted {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {e : X ≃ᵐ Y} (a : MeasurePreserving e μ ν)
    {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞} (b : ∀ x, f x = g (e x)) :
    MeasurePreserving e (μ.withDensity f) (ν.withDensity g) := by
  refine ⟨a.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply a.measurable hs,withDensity_apply _ (a.measurable hs),
    withDensity_apply _ hs,← a.setLIntegral_comp_preimage_emb e.measurableEmbedding]
  exact lintegral_congr b

variable {N T l k : ℕ} [NeZero N] [NeZero T] [NeZero l]
  (F : Config N → Config N → Gauge N → ℝ≥0∞)

def cycle (F : Config N → Config N → Gauge N → ℝ≥0∞)
    (U : Rect.Edge N N T → GroupQ) : ℝ≥0∞ :=
  let p := (ringBonds N T).symm ((latticeBonds N T).symm U)
  ∏ t : Fin T, F (p t).1 (p (finRotate _ t)).1 (p t).2

theorem flatten_density (e : T = l*(k+1)) (z : Projection.Fine N l k) :
    extended (micro F k) z = cycle F (flatten N e z) := by
  subst T
  let p := (pack (Config N) (Gauge N) l k).symm z
  have h := micro_cycle F p
  rw [show pack (Config N) (Gauge N) l k p = z from MeasurableEquiv.apply_symm_apply _ _] at h
  refine h.trans ?_
  change _ = cycle F (latticeBonds _ _ (ringBonds _ _ p))
  simp only [cycle,MeasurableEquiv.symm_apply_apply]

theorem flatten_weighted (e : T = l*(k+1)) :
    MeasurePreserving (flatten N e)
      ((baseLaw N l k).withDensity (extended (micro F k)))
      ((product probability (Rect.Edge N N T)).withDensity (cycle F)) :=
  weighted (flatten_law e) (flatten_density F e)

omit [NeZero N] [NeZero T] [NeZero l] in
theorem packed_measurable
    (m : Measurable (fun p : (Config N × Config N) × Gauge N => F p.1.1 p.1.2 p.2)) :
    Measurable (extended (n := l) (micro F k)) :=
  extended_meas (micro_meas m k)

end KSVacuum.Haar.Forest.Rect.Slices
