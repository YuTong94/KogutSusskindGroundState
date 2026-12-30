import KSVacuum.WeakQuotientCancel

/-!
# A quotient law from a triangular map of the full space
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume

open scoped ENNReal

variable {P Q X Y : Type} [MeasureSpace P] [MeasureSpace Q] [MeasureSpace X] [MeasureSpace Y]
  [AddCommGroup Q] [MeasurableAdd₂ Q] [MeasurableNeg Q]

/-- The full map can translate the gauge coordinates by a function of
the base point. Its action on the quotient is independent of the gauge. -/
structure Triangular (P Q X Y : Type) [MeasureSpace P] [MeasureSpace Q] [MeasureSpace X]
    [MeasureSpace Y] [AddCommGroup Q] where
  full : P × X ≃ᵐ Q × Y
  gauge : P ≃ᵐ Q
  offset : X → Q
  measurable : Measurable offset
  base : X → Y
  compute : ∀ p x, full (p,x) = (gauge p + offset x,base x)

namespace Triangular

variable (e : Triangular P Q X Y)

def subtract : Q × X ≃ᵐ Q × X :=
  (MeasurableEquiv.prodComm : Q × X ≃ᵐ X × Q).trans
    ((Weak.Gaussian.center e.offset e.measurable).trans MeasurableEquiv.prodComm)

def direct : Separated.Chart Q X Y where
  full := e.subtract.trans ((e.gauge.symm.prodCongr (.refl X)).trans e.full)
  base := e.base
  over q x := by
    change e.full (e.gauge.symm (q-e.offset x),x) = _
    rw [e.compute,e.gauge.apply_symm_apply,sub_add_cancel]

def split : X ≃ᵐ Y := e.direct.reduce 0

@[simp] theorem split_apply (x : X) : e.split x = e.base x := rfl

variable [Measure.IsAddRightInvariant (volume : Measure Q)]
  [SigmaFinite (volume : Measure Q)] [SFinite (volume : Measure X)]

theorem subtract_law :
    MeasurePreserving e.subtract (volume.prod volume) (volume.prod volume) :=
  Measure.measurePreserving_swap.comp
    ((Weak.Gaussian.center_law e.offset e.measurable).comp Measure.measurePreserving_swap)

theorem law [NeZero (volume : Measure Q)] [SFinite (volume : Measure P)]
    [SFinite (volume : Measure Y)] {c : ℝ≥0∞}
    (g : MeasurePreserving e.gauge volume volume)
    (h : MeasurePreserving e.full (volume.prod volume) (c • (volume.prod volume))) :
    MeasurePreserving e.split volume (c • volume) := by
  have t := (g.symm e.gauge).prod (MeasurePreserving.id (volume : Measure X))
  exact e.direct.reduce_law 0 (h.comp (t.comp e.subtract_law))

end Triangular

end KSVacuum.QuotientVolume
