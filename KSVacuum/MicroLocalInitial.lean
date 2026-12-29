import KSVacuum.MicroLocalLifted
import KSVacuum.MicroLocalNext
import KSVacuum.MicroLocalBase

/-!
# Preservation of locality through the regularized zeroth transport integral
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}
variable {m z : ℝ} (b : Room r k l m z p) (d : Tame r z (faster p) a C f)

def chargeInitial (r l m z p C : ℝ) :=
  ‖startL‖ * max (2*C/spanRadius r l m 2) (tangentPrice r l m z C / spanRadius r l m 2 / p)

include b d in
theorem tame_initial :
    Tame r k p a (chargeInitial r l m z p C) (initialCoeff r f) := by
  have v : 0 ≤ 2*C/spanRadius r l m 2 := div_nonneg (by linarith [d.nonneg])
    (spanRadius_pos b.small b.two zero_lt_two).le
  apply functional startL (P := alongD r f) v b.rate.pos
    (D := tangentPrice r l m z C / spanRadius r l m 2 / p)
  · intro x h
    exact initialCoeff_smooth b.small (h.admissible b.inner b.small) (b.source d h)
  · intro x h t
    rw [alongD_apply (b.source d h)]
    exact (d.restrict b.small b.three.le).direction b.small b.two zero_lt_two
      (b.fit h t) (h.track_velocity b.inner b.small t)
  exact fun _ _ _ hx hy w t => along_change b d hx hy w t

theorem tame_zero (h : Level k) (v : Level p) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ C, ∀ (N M : ℕ) [NeZero N] [NeZero M] (e : SpatialEdge N M),
      Tame r k p e.1 C (edgeCoeff r 0 e) := by
  obtain ⟨l,hl,kl⟩ := h.larger
  obtain ⟨m,hm,lm⟩ := hl.larger
  obtain ⟨z,hz,mz⟩ := hm.larger
  obtain ⟨g,hg,zg⟩ := hz.larger
  filter_upwards [room_later h v kl lm mz] with r t
  refine ⟨chargeInitial r l m z p (chargeFirst r z g),?_⟩
  intro N M _ _ e
  rw [edgeCoeff]
  exact tame_initial t (tame_first t.small hz hg zg v.faster_level.pos t.fast e)

end KSVacuum.Physical.MicroEuler.Locality
