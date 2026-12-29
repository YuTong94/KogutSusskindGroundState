import KSVacuum.CoverKernelThermalClock
import KSVacuum.CoverKernelFinePaired
import KSVacuum.MicroLocalRanges

/-!
# A single terminal tensor at both clock lengths
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Slices

open Physical Mesh TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven.Slab.Elliptic Uneven.Slab

open TimeRing Mesh.RunPlan ScheduledRun Mesh.MicroSlice

variable {N m n j : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
  {θ : Oscillator.Threshold} [NeZero N]
  (v : Mesh.MicroSlice.Parameters m c) (d : Size N) (hx : 0 < x) (hδ : 0 < c*g.b/x)
  (p : Weak.Constants m θ c) {J : ℝ}

/-- The two selected terminal actions, their common coefficient list and
the two concrete rectangular histories which produced them. -/
structure ThermalPair (v : Mesh.MicroSlice.Parameters m c) (d : Size N) (p : Weak.Constants m θ c)
    (g : Weak.Split m hm N x) (hx : 0 < x) (hδ : 0 < c*g.b/x) (J : ℝ) where
  regular : Microscopic.RegularPair d p g hx hδ J
  j : ℕ
  first : ScheduledRun g (θ.periods (c*g.b/x)) (firstPitch m N) j
  second : ScheduledRun g (2*θ.periods (c*g.b/x)) (firstPitch m N) j
  initial : Entries
  F : Entries
  canonical : F = first.plan.square.finalEntries v.time le_rfl v.rate v.small v.α v.A initial
  brief : first.Realizes v.time le_rfl v.rate v.small v.α v.A 1 v.H F
    regular.short.C regular.short.terminal
  extended : second.Realizes v.time le_rfl v.rate v.small v.α v.A 1 v.H F
    regular.long.C regular.long.terminal

theorem thermal_pair
    (ready : RectPlan.Ready m 200 (Nat.zero_lt_of_lt hm) (scale c) v.β v.τ v.P v.α v.A 1 c v.H v.L
      (x/Weak.R x^2) (lowerLength c*x) (upperLength θ c*x))
    (room : FineRoom m x) (h : ClockRoom c x)
    (q : Pays p (manyRate (standardWindows m (Nat.zero_lt_of_lt hm)) 200 1 c (scale c) / 2 / 2))
    (j₀ : perBond m (Nat.zero_lt_of_lt hm) v.α v.A (scale c) v.β 1 v.H ≤ J)
    (size : (m:ℝ)^2*Weak.R x^2 ≤ N) :
    Nonempty (ThermalPair v d p g hx hδ J) := by
  obtain ⟨j,a,b⟩ := scheduled_pair g θ v.large v.time hx room size
  have z := div_pos hx (Nat.cast_pos.mpr (NeZero.pos N))
  obtain ⟨G,S,w⟩ := common (ready.seed _ z (a.first_spacing hx))
  have y₁ : θ.periods (c*g.b/x) = roundedCount θ c g.b x 1 := (mul_one _).symm
  have y₂ : 2*θ.periods (c*g.b/x) = roundedCount θ c g.b x 2 := mul_comm _ _
  obtain ⟨⟨short,u,s⟩,f⟩ := a.thermal_clock v.time le_rfl v.rate v.small hx h y₁
    (by decide) (by decide) p d hδ ready v.active room w le_rfl zero_lt_one le_rfl q j₀
  obtain ⟨⟨long,t,l⟩,k⟩ := b.thermal_clock v.time le_rfl v.rate v.small hx h y₂
    (by decide) le_rfl p d hδ ready v.active room w le_rfl zero_lt_one le_rfl q j₀
  refine ⟨⟨⟨short,long,?_,f,k⟩,j,a,b,G,_,rfl,s,l⟩⟩
  rw [u,t,Nat.cast_mul,Nat.cast_ofNat,mul_left_comm]

end KSVacuum.Haar.Forest.Rect.Slices
