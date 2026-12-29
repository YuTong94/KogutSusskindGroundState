import KSVacuum.RegularActionMoment
import KSVacuum.CoverKernelRunCanonical

/-!
# Common terminal spacing range for all restricted moments
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open Finset Real
variable {X Y n i : ℕ} [NeZero X] [NeZero Y] {c B β α A C ρ : ℝ}
  {U V : GridLevel X Y c B β} (t : GridRun X Y c B β n)
  {G : Entries} {z : ℕ → ℝ}

def MomentRange (α A B β ρ b : ℝ) :=
  ∀ z, 0 < z → z ≤ b → ReadyBounds α A B β ρ z

theorem moment_range (h : 0 < ρ) (p : 0 < B) : Weak.small (MomentRange α A B β ρ) := by
  obtain ⟨x,e,r,g⟩ := bounds_eventually (α := α) (C := A) (β := β) h p
  exact ⟨x,e,r,fun _ _ d z a u => g z a (u.trans d)⟩

variable {t} {b : ℝ}
theorem GridRun.Iterates.withMoments (g : t.Iterates G α A ρ z) (p : 0 < α)
    (d : 0 < n) (a : 0 < z 0) (h : MomentRange α A B β ρ b) (e : z n ≤ b) :
    t.WithMoments G α A ρ z :=
  ⟨g,p,a,d,fun _ w =>
    h _ (t.positive g.steps.spacing a w) ((t.growing g.steps.spacing a w le_rfl).trans e)⟩

namespace RunPlan
variable {N q l m j : ℕ} [NeZero N] {hc : 0 < c} {sf : scale c ≤ B}
  {r₀ : Elliptic.Rate B β} {small : 2*β ≤ jointExponent B}
  {a : RunPlan N q l m n j}

theorem Canonical.withMoments (d : a.Canonical hc sf r₀ small α A ρ G z)
    (p : 0 < α) (u : 0 < z 0) (h : MomentRange α A B β ρ b) (e : z (j+1) ≤ b) :
    (a.run hc sf r₀ small).WithMoments G α A ρ z :=
  d.actual.withMoments p (Nat.succ_pos _) u h e

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
