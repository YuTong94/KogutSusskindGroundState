import KSVacuum.CoverKernelRunBoxAxes

/-!
# Production of the same output list on two periodic boxes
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

/-- Physical equality on a pair of boxes without a divisibility
hypothesis on any of their three periods. -/
theorem same_box_move (e : i < j+1)
    (u : ((a.run hc sf r₀ small).level i).Invariant G)
    (u' : ((b.run hc sf r₀ small).level i).Invariant G)
    (v : Series.Admissible G α A) (p : 0 < α)
    (sz : ((a.run hc sf r₀ small).move i e).Fits α A)
    (sz' : ((b.run hc sf r₀ small).move i e).Fits α A)
    (hz : 0 < z) (uz : z ≤ 1) :
    ((a.run hc sf r₀ small).move i e).output α A G =
      ((b.run hc sf r₀ small).move i e).output α A G ∧
    ((a.run hc sf r₀ small).move i e).scalar α A G z /
      ((a.run hc sf r₀ small).level (i+1)).sites =
    ((b.run hc sf r₀ small).move i e).scalar α A G z /
      ((b.run hc sf r₀ small).level (i+1)).sites := by
  cases i with
  | zero =>
    have x := a.box_initial b w
    exact ((a.run hc sf r₀ small).move 0 e).on_period
      ((b.run hc sf r₀ small).level 0) ((b.run hc sf r₀ small).level 1)
      ((b.run hc sf r₀ small).move 0 e).P (a.equal_responses b hc sf r₀ small w 0)
      x x b.initial_time (fun _ _ => rfl) u u' v p sz sz' hz uz
  | succ i =>
    have t := Nat.lt_of_succ_lt_succ e
    have x := a.box_later b t
    exact ((a.run hc sf r₀ small).move (i+1) e).on_period
      ((b.run hc sf r₀ small).level (i+1)) ((b.run hc sf r₀ small).level (i+1+1))
      ((b.run hc sf r₀ small).move (i+1) e).P (a.equal_responses b hc sf r₀ small w (i+1))
      x x (b.later_time t) (fun _ _ => rfl) u u' v p sz sz' hz uz

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
