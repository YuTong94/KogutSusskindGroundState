import KSVacuum.WeakQuotientPhysicalForest
import KSVacuum.WeakQuotientJacobian

/-!
# Full output and reference from the exact twisted block readout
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
    {K : Type} [Fintype K] (label : K ≃ FreeSlots P)
    {read : Circle.Data N (S*d) → Circle.Data M S} (m : Measurable read)

def output : Batch P.Star ≃ᵐ Circle.Data M S :=
  q.change.symm.trans (Labels.ports (parentIndex P)).symm

omit [NeZero N] [NeZero d] in
theorem output_law : MeasurePreserving (output q) volume volume :=
  ((Labels.ports_law (parentIndex P)).symm (Labels.ports _)).comp (q.law.symm _)

omit [NeZero N] [NeZero d] in
theorem output_add (x y : Batch P.Star) : output q (x+y) = output q x + output q y := by
  apply (output q).symm.injective
  have u (v w : Circle.Data M S) :
      (output q).symm (v+w) = (output q).symm v + (output q).symm w :=
    q.add (Labels.ports (parentIndex P) v) (Labels.ports (parentIndex P) w)
  rw [u,MeasurableEquiv.symm_apply_apply,MeasurableEquiv.symm_apply_apply,
    MeasurableEquiv.symm_apply_apply]

def basisFree (u : FreeSlots P → ℝ) : Circle.Data N (S*d) :=
  (h.chart τ R q).normalize.symm (0,0,u)

def basisStar (v : Batch P.Star) : Circle.Data N (S*d) :=
  (h.chart τ R q).normalize.symm (0,v,0)

def blockData :
    Block.Data P.Star (FreeSlots P) (h.anchors.Lost S d → ℝ)
      (Circle.Data N (S*d)) (Circle.Data M S) (K → ℝ) where
  forest := (h.chart τ R q).normalize
  forest_law := h.chart_law τ R q
  coarse := output q
  coarse_law := output_law q
  free := (MeasurableEquiv.piCongrLeft (fun _ => ℝ) label).symm
  free_law := (volume_measurePreserving_piCongrLeft (fun _ => ℝ) label).symm
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) label)
  lower u := (output q).symm (read (h.basisFree τ R q u))
  reference v := ((h.chart τ R q).normalize (h.crossing.place d (output q v))).2.2
  lower_meas := (output q).symm.measurable.comp (m.comp
    ((h.chart τ R q).normalize.symm.measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  reference_meas := (h.chart τ R q).normalize.measurable.snd.snd.comp
    ((h.crossing.place_meas S d).comp (output q).measurable)

end Aligned

end KSVacuum.QuotientVolume.Torus
