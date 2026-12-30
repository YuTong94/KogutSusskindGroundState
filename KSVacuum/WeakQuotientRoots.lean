import KSVacuum.WeakQuotientPosition
import KSVacuum.WeakQuotientCut

/-!
# The retained slots are exactly the colour triples at the forest roots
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
variable (h : Aligned P)

omit [NeZero d] in
theorem site_iff (x : SpatialSite N N) :
    spatialSiteEquiv N x ∈ h.anchors.sites ↔
      P.east.coord x.1 = 0 ∧ P.north.coord x.2 = 0 := by
  constructor
  · intro q
    obtain ⟨v,_,e⟩ := mem_image.mp q
    obtain ⟨u,rfl⟩ := (spatialSiteEquiv M).surjective v
    rw [h.anchors_embed] at e
    obtain rfl := (spatialSiteEquiv N).injective e
    exact ⟨(P.east.at_base _).2,(P.north.at_base _).2⟩
  rintro ⟨p,q⟩
  obtain ⟨i,s⟩ := (P.east.root_iff _).mp p
  obtain ⟨j,t⟩ := (P.north.root_iff _).mp q
  have e : x = (P.east.base i,P.north.base j) := Prod.ext s t
  rw [e,← show h.anchors.embed (spatialSiteEquiv M (i,j)) =
      spatialSiteEquiv N (P.east.base i,P.north.base j) from h.anchors_embed _]
  exact h.anchors.mem _

theorem origin_rooted (j : Fin S) (i : Fin d) (v : Sites N) :
    P.rooted (origin N S d ((j,i),v)) ↔ i.val = 0 ∧ v ∈ h.anchors.sites := by
  obtain ⟨x,rfl⟩ := (spatialSiteEquiv N).surjective v
  rw [Rect.Mesh.rooted,position_time,(h.time j i).2,h.site_iff]
  simp only [origin,Equiv.coe_fn_mk,Equiv.symm_apply_apply]
  omega

theorem coordinate_root (j : Fin S) (p : Circle.GaugeIndex N d) :
    P.height (coordinate N S d (j,p)).1 = 0 ↔ kept (NeZero.pos N) h.anchors.sites p := by
  obtain ⟨i,v,c⟩ := p
  rw [P.height_zero,coordinate_apply]
  change P.rooted (origin _ _ _ _) ↔ _
  rw [h.origin_rooted]
  by_cases q : v = root (NeZero.pos N)
  · simp only [kept,q,↓reduceIte,h.anchors.has_root,and_true,turn_value]
    split <;> omega
  simp [kept,q]

end Aligned

end KSVacuum.QuotientVolume.Torus
