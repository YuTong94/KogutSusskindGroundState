import KSVacuum.CoverKernelRunCanonical

/-!
# Identification of the full terminal scalar and list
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
variable [NeZero N] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

variable {G : Entries} {α A ρ : ℝ} {s : ℕ → ℝ}

theorem canonical (u : (a.run hc sf r₀ small).Iterates G α A ρ s)
    (v : (a.square.run hc sf r₀ small).Iterates G α A ρ s) (p : 0 < α)
    (start : 0 < s 0) (stop : s (j+1) ≤ 1) :
    a.Canonical hc sf r₀ small α A ρ G s := by
  have d : ∀ i < j+1, 0 < s i ∧ s i ≤ 1 := fun i e =>
    ⟨(a.run hc sf r₀ small).positive u.steps.spacing start e.le,
      ((a.run hc sf r₀ small).growing u.steps.spacing start e.le le_rfl).trans stop⟩
  have r := a.same_lists a.square hc sf r₀ small le_rfl (fun i e => u.valid i e.le)
    p u.fits v.fits le_rfl
  refine ⟨u,v,r,?_⟩
  intro R
  have w := a.square.total_linear a hc sf r₀ small le_rfl (fun i e => v.valid i e.le)
    p v.fits u.fits d R
  rw [(a.terminal_counts hc sf r₀ small).2.2.1,(a.square.terminal_counts hc sf r₀ small).2.2.1] at w
  exact w

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
