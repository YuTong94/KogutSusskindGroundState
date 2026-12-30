import KSVacuum.WeakQuotientBranch

/-!
# Separating an internal gradient with an oriented forest of unit pivots
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume

open scoped ENNReal

variable {H X U : Type} [Fintype H] [MeasureSpace X] [MeasureSpace U]
    [AddCommGroup X] [AddCommGroup U] [MeasurableAdd₂ U] [MeasurableNeg U]

/-- The row relabelling may include unit determinant changes of
frame on the non-forest components. -/
structure ForestChart (H X U : Type) [Fintype H] [MeasureSpace X] [MeasureSpace U]
    [AddCommGroup X] [AddCommGroup U] where
  branch : Branch H
  layout : X ≃ᵐ (H → ℝ) × U
  layout_add : ∀ x y, layout (x+y) = layout x + layout y
  layout_law : MeasurePreserving layout volume (volume.prod volume)
  gradient : (H → ℝ) → X
  gradient_add : ∀ p q, gradient (p+q) = gradient p + gradient q
  gradient_meas : Measurable gradient
  tree : ∀ p, (layout (gradient p)).1 = branch.matrix p

namespace ForestChart
variable (f : ForestChart H X U)

def normalize : X ≃ᵐ (H → ℝ) × U :=
  (f.layout.trans (f.branch.rowsEquiv.symm.prodCongr (.refl _))).trans
    (Weak.Gaussian.center _ (f.layout.measurable.snd.comp f.gradient_meas))

theorem normalize_apply (x : X) :
    f.normalize x =
      let y := f.layout x
      let p := f.branch.rowsEquiv.symm y.1
      (p,y.2 - (f.layout (f.gradient p)).2) := rfl

theorem normalize_law [SFinite (volume : Measure U)]
    [Measure.IsAddRightInvariant (volume : Measure U)] :
    MeasurePreserving f.normalize volume (volume.prod volume) :=
  (Weak.Gaussian.center_law _ (f.layout.measurable.snd.comp f.gradient_meas)).comp
    (((f.branch.rows_law.symm f.branch.rowsEquiv).prod
      (MeasurePreserving.id volume)).comp f.layout_law)

theorem normalize_add (x y : X) :
    f.normalize (x+y) = f.normalize x + f.normalize y := by
  simp only [normalize_apply,f.layout_add,Prod.fst_add,Prod.snd_add,f.branch.rows_add,
    f.gradient_add]
  apply Prod.ext
  · rfl
  simp only [Prod.snd_add]
  abel

theorem normalize_gradient (p : H → ℝ) : f.normalize (f.gradient p) = (p,0) := by
  have t : (f.layout (f.gradient p)).1 = f.branch.rowsEquiv p := f.tree p
  simp only [normalize_apply,t,MeasurableEquiv.symm_apply_apply,sub_self]

end ForestChart

end KSVacuum.QuotientVolume
