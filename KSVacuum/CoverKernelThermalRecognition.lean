import KSVacuum.CoverKernelThermalRealizes
import KSVacuum.CoverKernelThermalReport

/-!
# Terminal recognition and a uniform action bound in every gauge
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

open Weak.TerminalChart

variable {a hc sf r₀ small} {α A ρ H S J : ℝ} {F : Entries}
  {D : RestrictedAction (Bond g.L l) x J}

private theorem moved (a : ScheduledRun g l n j) (hc : 0 < c) (sf : scale c ≤ B)
    (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
    (U : Terminal g.L l) (u : Vertex g.L l → GroupQ) :
    let V := (a.plan.run hc sf r₀ small).level (j+1)
    ∃ f : Vert V.N V.M V.T → GroupQ,
      (a.target hc sf r₀ small).symm (act g.pos U u) =
        changeFrame ((a.target hc sf r₀ small).symm U) f := by
  let : NeZero (g.L*m^(j-j)) := ⟨(a.plan.spatial_pos _).ne'⟩
  let : NeZero (l*m^(j-j)) := ⟨(a.plan.temporal_pos _).ne'⟩
  exact report_frame (last_count (m := m) (j := j) g.L) (last_count (m := m) (j := j) l)
    g.pos U u

variable (h : a.Realizes hc sf r₀ small α A ρ H F S D)
include h

theorem Realizes.frame_good (U : Terminal g.L l) (u : Vertex g.L l → GroupQ) :
    act g.pos U u ∈ D.good ↔ U ∈ D.good := by
  obtain ⟨f,e⟩ := moved a hc sf r₀ small U u
  rw [h.good,Set.mem_preimage,Set.mem_preimage,e]
  exact round_frame ..

theorem Realizes.frame_energy (U : Terminal g.L l) (u : Vertex g.L l → GroupQ) :
    a.terminalEnergy hc sf r₀ small F (act g.pos U u) =
      a.terminalEnergy hc sf r₀ small F U := by
  obtain ⟨f,e⟩ := moved a hc sf r₀ small U u
  rw [terminalEnergy,terminalEnergy,e]
  exact energy_frame h.trace h.invariant h.power h.valid _ _ _

theorem Realizes.frame_error (U : Terminal g.L l) (t : U ∈ D.good) (u : Vertex g.L l → GroupQ) :
    |D.action (act g.pos U u) - a.terminalEnergy hc sf r₀ small F U| ≤
      a.thermalError hc sf r₀ small α A ρ H := by
  rw [← h.frame_energy U u]
  exact h.error _ ((h.frame_good U u).mpr t)

omit h in
theorem Realizes.recognize (w : a.Realizes hc sf r₀ small α A 1 H F S D)
    (Ω : GroupQ) (z : Weak.Coordinates.Space g.pos (Fin l)) :
    edge g.pos Ω z ∈ D.good ↔
      (∀ j v, roundDistance (plaquette (expLinks (Weak.Coordinates.spatial g.pos z j) 1) v)
        ≤ g.b^Weak.η) ∧
      (∀ j v i, roundDistance (Weak.mixedFace (expLinks (Weak.Coordinates.spatial g.pos z j) 1)
        (expLinks (Weak.Coordinates.spatial g.pos z (finRotate l j)) 1)
        (Weak.timeExp (Weak.Coordinates.temporal g.pos z j) (Weak.TerminalChart.twist Ω j)) v i)
          ≤ g.b^Weak.η) := by
  let : NeZero (g.L*m^(j-j)) := ⟨(a.plan.spatial_pos _).ne'⟩
  let : NeZero (l*m^(j-j)) := ⟨(a.plan.temporal_pos _).ne'⟩
  rw [w.good,Set.mem_preimage]
  exact report_test (last_count (m := m) (j := j) g.L) (last_count (m := m) (j := j) l)
    g.pos g.grid.cut.pos Ω z

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
