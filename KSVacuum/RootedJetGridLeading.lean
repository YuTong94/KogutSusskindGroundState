import KSVacuum.RootedJetGridLimit

/-!
# Positive common exponent and leading-order control for the parity output
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {U V W : GridLevel X Y c B β} (h : GridMove U V)
  (p : 0 < α) (b : 0 ≤ A) (sz : h.Fits α A)
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
variable {G : Entries} {j r : ℕ}
variable (u : U.Invariant G) (a : Series.Admissible G α A)
  (hr : r ∈ rowDegrees j) {H K : ℝ}
variable (slow : h.Slow α) (f : Series.Admissible G α H)
open Finset
namespace GridMove

theorem exponent_pos : 0 < flatExponent h.w (rateOf β) (matrixPrice B β) B :=
  flatExponent_pos h.P h.w (h.step.input.exponent h.P) (h.step.input.assignment h.P U.D)
    h.step.input.rate.positive

include p slow u f in
theorem leading_copies (e : 0 < r) :
    ∀ᶠ i in atTop, Controlled (h.replicaEntries α H G i 0 r) α
      (flatLeadingTensorPrice h.w α H (rateOf β) (matrixPrice B β) B r) := by
  have t := h.step.input
  filter_upwards [eventually_ge_atTop (depthAt h.w α H (rateOf β) (matrixPrice B β) B)] with i hi
  have b := replica_fits (n := V.N) (m := V.M) (l := V.T) i
  exact (h.P.replica i).rescaledLeading_fixed h.w f p (t.exponent h.P) u.classical
    (repeat_period t.grids.child.east.toRepeats _) (repeat_period t.grids.child.north.toRepeats _)
    t.cover t.aspect (t.assignment h.P U.D) t.rate.positive (b.mono hi) slow b e

include p sz u a slow in
theorem leading (e : r ∈ rowDegrees 0) : Controlled (h.output α A G 0 r) α
    (flatLeadingTensorPrice h.w α A (rateOf β) (matrixPrice B β) B r) := by
  have l := (row_mem.mp e).1
  exact h.from_copies p sz u a e
    (h.leading_copies p u slow a (by unfold Local.Listed at l; omega))

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh
