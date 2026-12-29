import KSVacuum.RootedJetGridReprice
import KSVacuum.VarianceRootLabelledFixed

/-!
# One common exponent for every actual source after taking the cover limit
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

attribute [local irreducible] flatTensorPrice flatExponent

include p hr u slow f

theorem fixed_copies :
    ∀ᶠ i in atTop, Controlled (h.replicaEntries α H G i j r) α
      (flatTensorPrice h.w α H (rateOf β) (matrixPrice B β) B j r) := by
  have t := h.step.input
  filter_upwards [eventually_ge_atTop (depthAt h.w α H (rateOf β) (matrixPrice B β) B)] with i hi
  have b := replica_fits (n := V.N) (m := V.M) (l := V.T) i
  exact (h.P.replica i).rescaledJets_fixed h.w f p (t.exponent h.P) u.classical
    (repeat_period t.grids.child.east.toRepeats _) (repeat_period t.grids.child.north.toRepeats _)
    t.cover t.aspect (t.assignment h.P U.D) t.rate.positive (b.mono hi) slow b
    (row_mem.mp hr).1.orders.1 hr

include sz a

theorem fixed_output :
    Controlled (h.output α A G j r) α
      (flatTensorPrice h.w α H (rateOf β) (matrixPrice B β) B j r) :=
  h.bound_from_copies p sz u a hr f (h.fixed_copies p u hr slow f)

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh
