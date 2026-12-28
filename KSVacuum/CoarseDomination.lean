import KSVacuum.CoarseStage

/-!
# Coarse band comparison from a small-link frame and disjoint collars
-/

noncomputable section
open MeasureTheory Set
open scoped Quaternion
namespace KSVacuum.Bands.Geometry
open Haar

variable {κ ι V : Type} {r s t d e D : ℝ}

namespace Grid
variable [Fintype ι] [Fintype κ] (G : Grid V (Slots κ ι))


def filling (sep : G.Separated (range aSlot) (range bSlot) r)
    (frames : ∀ U, G.regular U d → G.inFrame U r)
    (he : 0 < e) (hs : e ≤ 1) (bill : Haar.boxLoss e (Fintype.card ι) ≤ D)
    (budget : d + 72*r^2 + 4*e^2 ≤ t) : Filling (G.stage d t) D where
  ι := ι
  m := product probability κ
  r := e
  pos := he
  small := hs
  cost := bill
  A := G.accepted t
  H := G.accepted d
  ordinary := G.accepted_meas t
  strict := G.accepted_meas d
  src := G.accepted_projection d t d
  dst := G.accepted_projection d t t
  centers := by
    rintro i j ⟨x,z,h⟩ ⟨y,w,k⟩
    let U := assemble ((i,x),z)
    let W := assemble ((y,j),w)
    change G.regular U d at h
    change G.regular W d at k
    obtain ⟨P,a,b,m⟩ := sep.completion h (frames U h) k (frames W k) budget
    have q : assemble ((i,j),P ∘ rest) = P := assembly a b
    refine ⟨P ∘ rest, fun v hv => m ?_⟩
    change assemble ((i,j),v) ∈ patch P (e^2)
    exact q ▸ patch_assembly (x := i) (y := j) (by positivity) hv

variable (sep : G.Separated (range aSlot) (range bSlot) r)
    (frames : ∀ U, G.regular U d → G.inFrame U r)
    (he : 0 < e) (hs : e ≤ 1) (bill : Haar.boxLoss e (Fintype.card ι) ≤ D)
    (budget : d + 72*r^2 + 4*e^2 ≤ t)

include sep frames he hs bill budget in
theorem coarse : (G.stage d t).Dominates (discount D) :=
  (G.filling sep frames he hs bill budget).dominates

end Grid
end KSVacuum.Bands.Geometry
