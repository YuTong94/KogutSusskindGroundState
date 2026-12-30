import KSVacuum.WeakQuotientAligned

/-!
# Spatial boundary crossings are the half-open cell transitions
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

def cut (P : Rect.Mesh d N N (S*d) M M S) (e : Haar.Edge N) : Bool :=
  let x := (spatialSiteEquiv N).symm e.1
  match e.2 with
  | .x => decide (¬P.east.coord x.1 + 1 < P.east.length (P.east.owner x.1))
  | .y => decide (¬P.north.coord x.2 + 1 < P.north.length (P.north.owner x.2))

variable (h : Aligned P)

omit [NeZero d] in
theorem project_step (e : Haar.Edge N) :
    h.anchors.project (target (NeZero.pos N) e) =
      if cut P e then target (NeZero.pos M) (h.anchors.project e.1,e.2)
      else h.anchors.project e.1 := by
  obtain ⟨v,i⟩ := e
  obtain ⟨x,rfl⟩ := (spatialSiteEquiv N).surjective v
  rw [← spatial_target,h.anchors_project]
  simp only [cut,Equiv.symm_apply_apply,h.anchors_project]
  rw [← spatial_target]
  cases i with
  | x =>
    by_cases q : P.east.coord x.1 + 1 < P.east.length (P.east.owner x.1)
    · simp [spatialStep,q,(P.east.forward _ q).1]
    simp [spatialStep,q,(P.east.across _ q).1]
  | y =>
    by_cases q : P.north.coord x.2 + 1 < P.north.length (P.north.owner x.2)
    · simp [spatialStep,q,(P.north.forward _ q).1]
    simp [spatialStep,q,(P.north.across _ q).1]

def crossing : h.anchors.Crossings := ⟨cut P,h.project_step⟩

end Aligned

end KSVacuum.QuotientVolume.Torus
