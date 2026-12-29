import KSVacuum.RootedJetGridLeading
import KSVacuum.CoverKernelCutoffCover
import KSVacuum.RootedJetGridRank

/-!
# Estimating fixed chart entries with a smaller list budget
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
include p u a f

theorem copy_eq : h.replicaEntries α A G =ᶠ[atTop] h.replicaEntries α H G :=
  h.step.input.replicatedJets_bound_eq h.P h.w a f p (h.step.input.exponent h.P)
    u.classical (h.step.input.assignment h.P U.D)

theorem output_eq : h.output α A G = h.output α H G :=
  congrArg parityMean (h.step.input.coverEntries_bound_eq h.P h.w a f p
    (h.step.input.exponent h.P) u.classical (h.step.input.assignment h.P U.D))

include sz

include hr in
theorem bound_from_copies
    (v : ∀ᶠ i in atTop, Controlled (h.replicaEntries α H G i j r) α K) :
    Controlled (h.output α A G j r) α K :=
  h.change_budget p sz u a hr (h.copy_eq p u a f) v

include slow in
theorem leading_budget (e : r ∈ rowDegrees 0) :
    Controlled (h.output α A G 0 r) α
      (flatLeadingTensorPrice h.w α H (rateOf β) (matrixPrice B β) B r) := by
  have l := (row_mem.mp e).1
  exact h.bound_from_copies p sz u a e f
    (h.leading_copies p u slow f (by unfold Local.Listed at l; omega))

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh
