import KSVacuum.CoverKernelRunActual
import KSVacuum.VarianceSymmetryParityTime

/-!
# One physical transfer at two distinct temporal periods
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
variable {l' : ℕ} (a : RunPlan N q l m n j) (b : RunPlan N q l' m n j)
variable [NeZero N] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {G : Entries} {α A z : ℝ}

private theorem at_time {U V : GridLevel N N c B β} (h : GridMove U V)
    {R r : ℕ} [NeZero R] [NeZero r] (Q : Mesh h.k U.N U.M R V.N V.M r)
    (u : U.Invariant G) (v : Series.Admissible G α A) (p : 0 < α)
    (sz : h.Fits α A)
    (sz' : FitsWindow V.N V.M r (depthAt h.w α A (rateOf β) (matrixPrice B β) B))
    (hz : 0 < z) (uz : z ≤ 1)
    (x : h.P.east.axis = Q.east.axis) (y : h.P.north.axis = Q.north.axis)
    (s : ∀ τ, Q.time.axis.t τ = τ*h.k) (o : Ordinary Q.time) :
    h.output α A G = Q.parityEntries h.w α A (rateOf β) (matrixPrice B β) B U.D G ∧
    h.scalar α A G z / V.T = Q.coverScalar h.w α A (rateOf β) (matrixPrice B β) B U.D G z / r := by
  have t := h.step.input
  have d := h.P.parity_time Q h.w t.grids.child.east.toRepeats t.grids.child.north.toRepeats
    t.cover t.aspect u.periodic.classical u.periodic.lower v p (t.exponent h.P)
    (t.assignment h.P U.D) u.classical t.rate.positive u.lower sz sz' hz uz x y
    t.grids.time h.time s o
  exact ⟨d.1,d.2.1⟩

/-- Time periods can vary independently with no divisibility relation.
The tensor arrays coincide and the scalar per parent time slice agrees. -/
theorem same_output (e : i < j+1)
    (u : ((a.run hc sf r₀ small).level i).Invariant G) (v : Series.Admissible G α A)
    (p : 0 < α)
    (sz : ((a.run hc sf r₀ small).move i e).Fits α A)
    (sz' : ((b.run hc sf r₀ small).move i e).Fits α A)
    (hz : 0 < z) (uz : z ≤ 1) :
    ((a.run hc sf r₀ small).move i e).output α A G =
      ((b.run hc sf r₀ small).move i e).output α A G ∧
    ((a.run hc sf r₀ small).move i e).scalar α A G z /
      ((a.run hc sf r₀ small).level (i+1)).T =
    ((b.run hc sf r₀ small).move i e).scalar α A G z /
      ((b.run hc sf r₀ small).level (i+1)).T := by
  cases i with
  | zero =>
    exact at_time ((a.run hc sf r₀ small).move 0 e)
      ((b.run hc sf r₀ small).move 0 e).P u v p sz sz' hz uz rfl rfl b.initial_time
      (fun _ _ => rfl)
  | succ i =>
    exact at_time ((a.run hc sf r₀ small).move (i+1) e)
      ((b.run hc sf r₀ small).move (i+1) e).P u v p sz sz' hz uz rfl rfl
      (b.later_time (Nat.lt_of_succ_lt_succ e)) (fun _ _ => rfl)

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
