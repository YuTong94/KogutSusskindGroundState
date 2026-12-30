import KSVacuum.WeakQuotientCrossings
import KSVacuum.RectForestBonds
import KSVacuum.MicroHeatSquare

/-!
# Aligned rectangular partitions give the anchor map of the gauge chart
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Physical.PW.Micro KSVacuum.QuotientVolume.Interval
open Fin.CommRing
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
    {P : Rect.Mesh d N N (S*d) M M S}

structure Aligned (P : Rect.Mesh d N N (S*d) M M S) : Prop where
  east : P.east.base 0 = 0
  north : P.north.base 0 = 0
  clock : ∀ j : Fin S, P.time.base (ZMod.finEquiv S j) = (d*j.val : ℕ)

theorem fin_cast (v : Fin N) : ZMod.finEquiv N v = (v.val : ZMod N) := by
  rw [← map_natCast (ZMod.finEquiv N),Fin.cast_val_eq_self]

theorem root_label : spatialSiteEquiv N 0 = root (NeZero.pos N) := by
  change ((ZMod.finEquiv N).symm 0,(ZMod.finEquiv N).symm 0) = _
  rw [map_zero]
  rfl

namespace Aligned

variable (h : Aligned P)

include h in
omit [NeZero N] [NeZero M] in
theorem time (j : Fin S) (i : Fin d) :
    P.time.owner (ZMod.finEquiv (S*d) (finProdFinEquiv (j,i))) = ZMod.finEquiv S j ∧
    P.time.coord (ZMod.finEquiv (S*d) (finProdFinEquiv (j,i))) = i.val := by
  have t := P.time.decode (ZMod.finEquiv S j) (i.isLt.trans_le (P.time.limits _).1)
  rw [h.clock] at t
  rw [fin_cast,show (finProdFinEquiv (j,i)).val = d*j.val + i.val by
    change i.val+d*j.val = _
    omega,Nat.cast_add]
  exact t

def anchors : Anchors (NeZero.pos N) (NeZero.pos M) where
  embed v := spatialSiteEquiv N
    (P.east.base ((spatialSiteEquiv M).symm v).1,P.north.base ((spatialSiteEquiv M).symm v).2)
  project v := spatialSiteEquiv M
    (P.east.owner ((spatialSiteEquiv N).symm v).1,P.north.owner ((spatialSiteEquiv N).symm v).2)
  left v := by
    simp only [Equiv.symm_apply_apply,(P.east.at_base _).1,(P.north.at_base _).1,
      Prod.mk.eta,Equiv.apply_symm_apply]
  based := by
    rw [← root_label,← root_label,Equiv.symm_apply_apply]
    exact congrArg (spatialSiteEquiv N) (Prod.ext h.east h.north)

omit [NeZero d]

theorem anchors_embed (v : SpatialSite M M) :
    h.anchors.embed (spatialSiteEquiv M v) =
      spatialSiteEquiv N (P.east.base v.1,P.north.base v.2) := by
  simp [anchors]

theorem anchors_project (v : SpatialSite N N) :
    h.anchors.project (spatialSiteEquiv N v) =
      spatialSiteEquiv M (P.east.owner v.1,P.north.owner v.2) := by
  simp [anchors]

end Aligned

end KSVacuum.QuotientVolume.Torus
