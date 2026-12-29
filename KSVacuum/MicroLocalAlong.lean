import KSVacuum.MicroLocalPropagation
import KSVacuum.MicroLocalNearby

/-!
# The two nearby characteristics agree up to an exponentially small error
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
variable {v w : Path N M} {a : SpatialSite N M} {m n : ℕ}

variable (s : Small r) (b : x ∈ admissibleSet N M r) (c : y ∈ admissibleSet N M r)
    (u : ratio r ≤ q) (p : Agree a n x y)
include s b c u p

omit b c p in
theorem lower_rate : 0 ≤ 2*r*q^m := by
  have h := s.pos
  have j : 0 ≤ q := le_trans (by have := forcePrice_nonneg; unfold ratio; positivity) u
  positivity

theorem near_track (t : I) : CloseOn a (n/2) (2*r*q^(n/2)) (track r x t) (track r y t) := by
  have z := p.mono (show n/2+n/2 ≤ n by omega)
  have w := p.mono (show n/2 ≤ n by omega)
  have l : 0 ≤ 2*r*q^(n/2) := lower_rate s u
  rw [track_apply,track_apply]
  refine ⟨l,?_,fun e h => orbit_site s b c u z h t,?_⟩
  · intro e h
    simp only [w.left e h,sub_self,norm_zero,l]
  intro e h
  simp only [Pi.smul_apply,w.face e h,sub_self,norm_zero,l]

theorem near_speed (t : I) :
    CloseOn a (n/2) (2*r*q^(n/2)) (trackSpeed r x t) (trackSpeed r y t) := by
  have z := p.mono (show n/2+n/2 ≤ n by omega)
  have w := p.mono (show n/2 ≤ n by omega)
  have l : 0 ≤ 2*r*q^(n/2) := lower_rate s u
  rw [trackSpeed_apply,trackSpeed_apply]
  refine ⟨l,?_,fun e h => motion_site s b c u z h t,?_⟩
  · intro e _
    simpa using l
  intro e h
  simp only [Pi.smul_apply,w.face e h,sub_self,norm_zero,l]

end KSVacuum.Physical.MicroEuler.Locality
