import KSVacuum.CoverKernelRunBoxMove
import KSVacuum.RootedJetGridIteration

/-!
# Period independence at every level and per-site scalar equality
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
variable [NeZero N] [NeZero N'] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable (w : a.word = b.word) {G : Entries} {α A z : ℝ}
include w
variable {ρ ρ' : ℝ} {s : ℕ → ℝ}
  (u : (a.run hc sf r₀ small).Iterates G α A ρ s)
  (v : (b.run hc sf r₀ small).Iterates G α A ρ' s) (p : 0 < α)
include u v p

theorem same_box_lists (e : i ≤ j+1) :
    (a.run hc sf r₀ small).lists α A G i = (b.run hc sf r₀ small).lists α A G i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := Nat.le_of_succ_le e
    have r := u.valid i h
    have y := (v.valid i h).1
    rw [← ih h] at y
    rw [GridRun.lists_next _ e,GridRun.lists_next _ e,← ih h]
    exact (a.same_box_move b hc sf r₀ small w e r.1 y r.2 p (u.fits i e e) (v.fits i e e)
      (z := 1) one_pos le_rfl).1

theorem same_box_scalars (e : i < j+1) (hz : 0 < s i) (uz : s i ≤ 1) :
    (a.run hc sf r₀ small).scalars α A G s i / ((a.run hc sf r₀ small).level (i+1)).sites =
    (b.run hc sf r₀ small).scalars α A G s i / ((b.run hc sf r₀ small).level (i+1)).sites := by
  have t := a.same_box_lists b hc sf r₀ small w u v p e.le
  have r := u.valid i e.le
  have y := (v.valid i e.le).1
  rw [← t] at y
  rw [GridRun.scalars,GridRun.scalars,dite_eq_left e,dite_eq_left e,← t]
  exact (a.same_box_move b hc sf r₀ small w e r.1 y r.2 p
    (u.fits i e e) (v.fits i e e) hz uz).2

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
