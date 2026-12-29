import KSVacuum.MicroLocalVelocity
import KSVacuum.MicroLocalAlong
import KSVacuum.MicroLocalRate

/-!
# Joint choice of characteristic, differentiation and locality margins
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
variable {m z : ℝ}

structure Room (r k l m z p : ℝ) : Prop where
  small : Small r
  inner : Level k
  rate : Level p
  one : k < l
  two : l < m
  three : m < z
  grow : ratio r ≤ (l-k)/4
  fast : ratio r ≤ faster p

theorem room_later (h : Level k) (u : Level p) (a : k < l) (b : l < m) (c : m < z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Room r k l m z p := by
  filter_upwards [small_eventually,small_ratio (show 0 < (l-k)/4 by linarith),
    small_ratio u.faster_level.pos] with r s g v
  exact ⟨s,h,u,a,b,c,g,v⟩

variable (b : Room r k l m z p)
include b

theorem Room.fit (h : Box r k x) (t : I) : Box r l (track r x t) :=
  h.track_mem b.inner b.small b.one b.grow t

theorem Room.source (d : Tame r z (faster p) a C f) (h : Box r k x) (t : I) :
    ContDiffAt ℂ ∞ f (track r x t) :=
  d.smooth ((b.fit h t).mono b.small (b.two.trans b.three).le)

theorem Room.scale (d : 0 ≤ D) (n : ℕ) :
    D*(faster p)^(n/2) ≤ D/p*p^n :=
  half_rate b.rate (by linarith only [b.rate.shrink,b.rate.faster_level.pos])
    b.rate.faster_level.pos.le d n

end KSVacuum.Physical.MicroEuler.Locality
