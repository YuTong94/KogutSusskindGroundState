import KSVacuum.CompactSliceLengths
import KSVacuum.CoverKernelCompactDuration

/-!
# A single measured time circle serving both stopping scales
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice.Parameters

open Physical Uneven.Slab Uneven.Slab.Elliptic FixedStop Real
variable {m N J : ℕ} {c x₀ X x y z ρ ε C : ℝ} (p : Parameters m c)

variable {p} (s : p.Cutoffs x₀ X J ρ)

structure Cutoffs.Sample (N : ℕ) (x : ℝ) where
  lower : x₀ ≤ x
  upper : x ≤ X
  long : FixedStop m N x s.y
  short : FixedStop m N x s.z
  k : ℕ
  t : ℝ
  ticks : long.Clock k c t

theorem Cutoffs.samples :
    ∃ L : ℕ, ∀ {N : ℕ}, L ≤ N → ∀ {x : ℝ}, x ∈ Set.Icc x₀ X →
      Nonempty (s.Sample N x) := by
  obtain ⟨L,a⟩ := s.first.zone.stops p.large X
  obtain ⟨K,b⟩ := s.regular.zone.stops p.large X
  refine ⟨max L K,?_⟩
  intro N h x hx
  obtain ⟨u⟩ := a ((le_max_left ..).trans h) hx.1 hx.2
  obtain ⟨v⟩ := b ((le_max_right ..).trans h) hx.1 hx.2
  obtain ⟨k,t,r⟩ := u.choose_clock p.time s.first.zone.time_room
  exact ⟨⟨hx.1,hx.2,u,v,k,t,r⟩⟩

namespace Cutoffs.Sample

variable {s} (a : s.Sample N x)
include a

theorem positive : 0 < x := s.first.zone.start.trans_le a.lower

theorem lift : a.short.Clock (a.k*m^(a.long.j-a.short.j)) c a.t :=
  a.ticks.lift a.positive s.before

theorem common : a.lift.inside = a.ticks.inside :=
  a.ticks.lift_inside a.positive s.before

theorem walk : 36*(x/N*c) ≤ 1 := s.first.walk a.long a.lower

theorem time : 0 < a.t := zero_lt_one.trans_le a.ticks.low

theorem duration : Projection.duration a.ticks.inside (c/N) = a.t/x :=
  a.ticks.duration a.positive

end Cutoffs.Sample

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice.Parameters
