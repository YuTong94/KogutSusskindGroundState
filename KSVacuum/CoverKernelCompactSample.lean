import KSVacuum.CompactSliceSecond
import KSVacuum.CoverKernelCompactRaw
import KSVacuum.CoverKernelCompactVolume

/-!
# The short stop on a common pair of time circles
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open Physical Microscopic Projection FixedStop RunPlan
namespace MicroSlice.Parameters.Cutoffs.Sample

variable {m N J : ℕ} {c x₀ X x ρ : ℝ} {p : Parameters m c}
  {s : p.Cutoffs x₀ X J ρ} (a : s.Sample N x) [NeZero N]

/-- The twice-periodic grid defining the comparison. -/
def frameRun : GridRun N N c (scale c) p.β (a.short.j+1) :=
  (a.lift.plan (by decide : 0 < 2)).run p.time le_rfl p.rate p.small

local notation "z₀" => spacing m (firstPitch m N) (x/N)

abbrev Starts (G : Entries) (S : ℝ) :=
  Initial (a.frameRun.level 0) (x/N) p.τ p.P 1 p.H S G

theorem starts : ∃ (G : Entries) (S : ℝ), a.Starts G S := by
  obtain ⟨G,S,g⟩ := a.lift.initial s.regular.zone a.lower a.upper le_rfl p.rate p.small
    s.regular.ready
  exact ⟨G,S,g 2 le_rfl (by decide)⟩

variable {G : Entries} {S : ℝ} (g : a.Starts G S)
include g in
theorem descent_steps {r : ℝ} (b : p.Usable x₀ X J r s.z) (q : r ≤ 1) :
    a.frameRun.HistorySteps p.α p.A r z₀
      (a.frameRun.lists p.α p.A G)
      (a.frameRun.scalars p.α p.A G z₀)
      (a.frameRun.charges p.α p.A r) :=
  (a.lift.canonical b.zone a.lower a.upper (by decide : 2 ≤ 2) (by decide : 2 ≤ 4)
    le_rfl p.rate p.small b.ready p.active (g.shrink q)).actual.steps

theorem retained_cap (i : ℕ) (e : i < a.short.j+1) :
    (a.frameRun.level (i+1)).sites * spacing m (firstPitch m N) (x/N) (i+1)^3 ≤
      ceilLength X c ^ 3 := by
  have t := a.lift.volume s.regular.zone a.lower a.upper (by decide : 2 ≤ 2)
    (by decide : 2 ≤ 4) le_rfl p.rate p.small
  rw [← a.short.last] at t
  exact ((a.lift.plan (by decide : 0 < 2)).retained_volume p.time le_rfl p.rate p.small
    (x/N) (Nat.le_of_lt_succ e)).le.trans t

end MicroSlice.Parameters.Cutoffs.Sample

end KSVacuum.Haar.Forest.Rect.Mesh
