import KSVacuum.RootedJetGridInvariant
import KSVacuum.RootedJetStepData
import KSVacuum.CoverKernelSpanTimeDiagonal

/-!
# The triangular equation for the parity-averaged physical output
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

theorem parity_add {r : ℕ} (F H : Coefficient r) :
    parityEntry (F+H) = parityEntry F + parityEntry H := by
  funext v I
  simp only [parityEntry,slideEntry,Pi.add_apply]
  ring

include p sz u a hr

theorem GridMove.equation : h.output α A G j r =
    (h.transfer α A).diagonal j (G j r) + h.output α A (lowerEntries j r G) j r := by
  have t := h.step.input
  have l := t.exponent h.P
  have m := t.assignment h.P U.D
  have e := t.equation h.P h.w a p l u.classical m t.rate.positive sz u.slots u.period hr
  have hj : j ≤ 4 := by have z := (row_mem.mp hr).1; unfold Local.Listed at z; omega
  have q := t.parity_diagonal h.w p l m sz (bound_nonneg a) (u.periodic j hj r) j
  exact (congrArg parityEntry e).trans ((parity_add _ _).trans (congrArg (· + _) q))

end KSVacuum.Haar.Forest.Rect.Mesh
