import KSVacuum.CoverKernelRunBoxStep
import KSVacuum.CoverKernelRunActual

/-!
# Spatial comparison for copies of the same word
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
variable {N' q' l' : ℕ} (a : RunPlan N q l m n j) (b : RunPlan N' q' l' m n j)

private theorem word_ext {u v : Pattern n} (e : u.p = v.p) : u = v := by
  cases u
  cases v
  cases e
  rfl

theorem uniform_word (x : N = q*m^j*n) (y : N' = q'*m^j*n) : a.word = b.word := by
  apply word_ext
  funext i
  exact (a.initial.uniform x i).trans (b.initial.uniform y i).symm

theorem box_initial (e : a.word = b.word) : a.initialMesh.east.axis = b.initialMesh.east.axis :=
  ordinary_axis (p := a.initialMesh.east) (q := b.initialMesh.east)
    (fun _ _ => rfl) (fun _ _ => rfl) fun i => congrArg (fun u : Pattern n => u.p i) e

theorem box_later (h : i < j) : (a.laterMesh h).east.axis = (b.laterMesh h).east.axis :=
  ordinary_axis (p := (a.laterMesh h).east) (q := (b.laterMesh h).east)
    (fun _ _ => rfl) (fun _ _ => rfl) fun i =>
      (a.later_space h i).trans (b.later_space h i).symm

variable [NeZero N] [NeZero N'] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

/-- The minimizers are selected from the same infinite problem, before
any choice of periodic quotient. -/
theorem equal_responses (e : a.word = b.word) (i : ℕ) :
    ((a.run hc sf r₀ small).level i).axes = ((b.run hc sf r₀ small).level i).axes := by
  cases i with
  | zero => rfl
  | succ i =>
    let p := pow_pos a.m_pos (min i j)
    exact congrArg (fun u : Pattern n =>
      (⟨_,u.axis p,u.axis p,Classical.choice (responses (complete_word u u p hc sf r₀ small) hc)⟩
        : AxisResponses c)) e

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
