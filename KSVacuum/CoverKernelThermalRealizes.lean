import KSVacuum.CoverKernelThermalFinal

/-!
# Witness for an actual terminal action including its invariant list
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Slices

open Physical Mesh TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven.Slab.Elliptic Uneven.Slab

open TimeRing Mesh.RunPlan
variable {N l m n j i : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
namespace ScheduledRun
variable (a : ScheduledRun g l n j) [NeZero N] {B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
local notation "t₀" => (a.plan.run hc sf r₀ small)
local notation "s₀" => (spacing m n (x/N))

local notation "U₀" => GridRun.level (a.plan.run hc sf r₀ small) (j+1)

def thermalError (α A ρ H : ℝ) :=
  4 * (H + windowCharge (standardWindows m a.plan.m_pos) α A B β ρ) *
    (U₀).sites * g.b ^ 4

def terminalEnergy (F : Entries) (U : Terminal g.L l) :=
  (U₀).energy F g.b ((a.target hc sf r₀ small).symm U)

/-- The same terminal list will be used with both clock lengths. Its scalar
and the microscopic density depend on the length and are kept explicit. -/
structure Realizes (α A ρ H : ℝ) (F : Entries) (S : ℝ)
    {J : ℝ} (D : RestrictedAction (Bond g.L l) x J) : Prop where
  power : 0 < α
  valid : Series.Admissible F α A
  trace : (U₀).TraceData
  invariant : (U₀).Invariant F
  resolved : ∃ φ, Resolved (U₀) (a.target hc sf r₀ small) ρ g.b F S
    (a.thermalError hc sf r₀ small α A ρ H) φ D

variable {a hc sf r₀ small} {α A ρ H S J : ℝ} {F : Entries} {D : RestrictedAction (Bond g.L l) x J}
  (h : a.Realizes hc sf r₀ small α A ρ H F S D)

include h

theorem Realizes.good :
    D.good = (a.target hc sf r₀ small).symm ⁻¹' (U₀).good ρ g.b := by
  obtain ⟨_,v⟩ := h.resolved
  exact v.good

theorem Realizes.error (U : Terminal g.L l) (v : U ∈ D.good) :
    |D.action U - a.terminalEnergy hc sf r₀ small F U| ≤
      a.thermalError hc sf r₀ small α A ρ H := by
  obtain ⟨_,w⟩ := h.resolved
  exact w.error U v

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
