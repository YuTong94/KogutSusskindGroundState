import KSVacuum.CoverKernelRunLinear
import KSVacuum.CoverKernelRunPrefix
import KSVacuum.RootedJetGridThreshold

/-!
# A reference period determined solely by the spatial plan
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {N q l m n j i : ℕ}

namespace RunPlan
variable (a : RunPlan N q l m n j)

include a in
theorem square : RunPlan N q q m n j :=
  ⟨a.q_pos,a.q_pos,a.spatial,a.spatial,a.large,a.lower,a.upper,a.pitch⟩

variable [NeZero N] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {G : Entries} {α A ρ : ℝ} {s : ℕ → ℝ}

theorem square_periods {L : ℝ} (d : (a.run hc sf r₀ small).Periods s L) :
    (a.square.run hc sf r₀ small).Periods s L := by
  intro i h
  have r := (d i h).1
  exact ⟨r,r,r⟩

theorem square_initial (h : ((a.run hc sf r₀ small).level 0).Invariant G) :
    ((a.square.run hc sf r₀ small).level 0).Invariant G :=
  ⟨h.classical,h.lower,h.slots,h.periodic⟩

/-- Terminal tensor computed with a fixed temporal period equal to the
terminal spatial count. No independent temporal count is used here. -/
def finalEntries (u : RunPlan N q q m n j) (α A : ℝ) (G : Entries) :=
  (u.run hc sf r₀ small).lists α A G (j+1)

/-- Entire scalar per terminal time slice from the same fixed period. -/
def finalRate (u : RunPlan N q q m n j) (α A : ℝ) (G : Entries) (s : ℕ → ℝ) (R : ℝ) :=
  (R * ((u.run hc sf r₀ small).level 0).T +
    ∑ i ∈ range (j+1), (u.run hc sf r₀ small).scalars α A G s i) / q

structure Canonical (α A ρ : ℝ) (G : Entries) (s : ℕ → ℝ) : Prop where
  actual : (a.run hc sf r₀ small).Iterates G α A ρ s
  reference : (a.square.run hc sf r₀ small).Iterates G α A ρ s
  tensor : (a.run hc sf r₀ small).lists α A G (j+1) = a.square.finalEntries hc sf r₀ small α A G
  linear : ∀ R : ℝ, R * ((a.run hc sf r₀ small).level 0).T +
    ∑ i ∈ range (j+1), (a.run hc sf r₀ small).scalars α A G s i =
    a.square.finalRate hc sf r₀ small α A G s R * l

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
