import KSVacuum.CoverKernelCompactSample

/-!
# Run data for all the ordinary and strict comparison triples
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

local notation "z₀" => spacing m (firstPitch m N) (x/N)
local notation "P₀" => a.lift.plan (by decide : 0 < 2)
local notation "t₀" => frameRun a

theorem lengths :
    ((t₀).level (a.short.j+1)).Length (z₀ (a.short.j+1)) (floorLength x₀ c) ∧
    2 ≤ c*(((t₀).level (a.short.j+1)).T*z₀ (a.short.j+1)) := by
  have e := (P₀).terminal_counts p.time le_rfl p.rate p.small
  have k := a.lift.lengths s.regular.zone a.lower a.upper (by decide : 2 ≤ 2)
    (by decide : 2 ≤ 4)
  have v := floor_pos s.regular.zone.start p.time
  rw [GridLevel.Length,frameRun,a.short.last,e.1,e.2.1,e.2.2.1]
  refine ⟨⟨by linarith only [v,k.1],by linarith only [v,k.1],by linarith only [v,k.2.2.1]⟩,?_⟩
  have t := a.lift.eq
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [t,a.lift.low]

theorem pitches (i : ℕ) (h : i < a.short.j+1) : ((t₀).move i h).k ≤ m^2 := by
  cases i with
  | zero => exact (P₀).upper
  | succ i => exact (P₀).lower.trans (P₀).upper

theorem axis_time (i : ℕ) (h : i < a.short.j+1) (u : ℤ) :
    ((t₀).move i h).P.time.axis.t u = u*((t₀).move i h).k := by
  cases i with
  | zero => exact (P₀).initial_time u
  | succ i => exact (P₀).later_time (Nat.lt_of_succ_lt_succ h) u

theorem windows : (t₀).Uses (standardWindows m p.positive) :=
  (P₀).uses p.time le_rfl p.rate p.small

variable {G : Entries} {S : ℝ} (g : a.Starts G S)

include g in
theorem iterates {r : ℝ} (b : p.Usable x₀ X J r s.z) (q : r ≤ 1) :
    (t₀).Iterates G p.α p.A r z₀ :=
  (a.lift.canonical b.zone a.lower a.upper (by decide : 2 ≤ 2) (by decide : 2 ≤ 4)
    le_rfl p.rate p.small b.ready p.active (g.shrink q)).actual

end MicroSlice.Parameters.Cutoffs.Sample

end KSVacuum.Haar.Forest.Rect.Mesh
