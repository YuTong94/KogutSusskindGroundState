import KSVacuum.WeakQuotientOrdering
import KSVacuum.WeakQuotientFrames

/-!
# The forest chart for the actual block at arbitrary temporal closure
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Physical.PW.Micro KSVacuum.QuotientVolume.Interval
open Fin.CommRing
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
    {P : Rect.Mesh d N N (S*d) M M S}

namespace Aligned
open KSVacuum.QuotientVolume.Star
variable (h : Aligned P) (τ : Fin S → Fin S) (R : Circle.Twist S) (q : Frames P.Star)

abbrev FreeSlots (P : Rect.Mesh d N N (S*d) M M S) := P.Residual × Fin 3

scoped instance batchAdd (I J : Type) [Fintype I] [Fintype J] :
    MeasurableAdd₂ (Batch I × (J → ℝ)) where
  measurable_add :=
    (measurable_fst.fst.add measurable_snd.fst).prodMk
      (measurable_fst.snd.add measurable_snd.snd)

scoped instance batchNeg (I J : Type) [Fintype I] [Fintype J] :
    MeasurableNeg (Batch I × (J → ℝ)) where
  measurable_neg := measurable_fst.neg.prodMk measurable_snd.neg

def chart :
    ForestChart (h.anchors.Lost S d) (Circle.Data N (S*d))
      (Batch P.Star × (FreeSlots P → ℝ)) where
  branch := h.oriented τ R
  layout := (Labels.label h.indices).trans
    ((MeasurableEquiv.refl _).prodCongr (q.change.prodCongr (.refl _)))
  layout_add x y := by
    change ((Labels.label h.indices (x+y)).1,
      q.change (Labels.label h.indices (x+y)).2.1,(Labels.label h.indices (x+y)).2.2) = _
    simp only [Labels.label_add,Prod.snd_add,Prod.fst_add,q.add]
    rfl
  layout_law := ((MeasurePreserving.id volume).prod
    (q.law.prod (MeasurePreserving.id volume))).comp (Labels.label_law h.indices)
  gradient := h.anchors.gradient (NeZero.pos d) τ R
  gradient_add := map_add (h.anchors.incidence (NeZero.pos d) τ R)
  gradient_meas := (h.anchors.incidence (NeZero.pos d) τ R).continuous_of_finiteDimensional.measurable
  tree _ := rfl

private theorem abstract_law {H X I J : Type} [Fintype H] [Fintype I] [Fintype J]
    [MeasureSpace X] [AddCommGroup X] (f : ForestChart H X (Batch I × (J → ℝ))) :
    MeasurePreserving f.normalize volume (volume.prod (volume.prod volume)) := by
  let : Measure.IsAddRightInvariant (volume : Measure (Batch I × (J → ℝ))) :=
    ⟨fun y => ((measurePreserving_add_right volume y.1).prod
      (measurePreserving_add_right volume y.2)).map_eq⟩
  exact f.normalize_law

theorem chart_law :
    MeasurePreserving (h.chart τ R q).normalize volume (volume.prod (volume.prod volume)) :=
  abstract_law (h.chart τ R q)

theorem chart_gradient (x : h.anchors.Lost S d → ℝ) :
    (h.chart τ R q).normalize (h.anchors.gradient (NeZero.pos d) τ R x) = (x,0,0) :=
  (h.chart τ R q).normalize_gradient x

end Aligned

end KSVacuum.QuotientVolume.Torus
