import KSVacuum.RootedJetGridRun
import KSVacuum.VarianceSymmetryParity
import KSVacuum.RootedJetRank

/-!
# Preservation of periodicity and all tensor symmetries on each grid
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

/-- Qualitative invariants of the actual list. The coefficient budget is
obtained separately by the rank argument. -/
structure GridLevel.Invariant (U : GridLevel X Y c B β) (G : Entries) : Prop where
  classical : ClassicalSymmetry G
  lower : LowerSymmetry G
  slots : SlotSymmetry G
  periodic : RepeatingOutputs U.N U.M 1 G

variable (u : U.Invariant G) (a : Series.Admissible G α A)

include u

theorem GridLevel.Invariant.period : RepeatingOutputs U.N U.M U.T G := by
  intro j hj r
  exact (u.periodic j hj r).tiled (layerTiling U.N U.M U.T)

theorem GridLevel.Invariant.truncate (j r : ℕ) : U.Invariant (lowerEntries j r G) :=
  ⟨lower_symmetric j r u.classical,lower_colour_symmetry j r u.lower,
    lower_slot_symmetry j r u.slots,u.periodic.truncate j r⟩

include p sz a

theorem GridMove.invariant : V.Invariant (h.output α A G) := by
  have t := h.step.input
  have e := t.grids.child.east.toRepeats
  have f := t.grids.child.north.toRepeats
  have q := t.exponent h.P
  have m := t.assignment h.P U.D
  have z := h.P.cover_paired t.grids.time h.time h.w e f t.cover t.aspect
    u.periodic.classical a p q m u.classical t.rate.positive u.periodic.lower sz
  have l := (h.P.physical_limits h.w a p q u.classical u.lower e f t.cover t.aspect m
    t.rate.positive sz u.period.classical u.period.lower (show (0:ℝ) < 1 from one_pos) le_rfl).2.1.parity
  exact ⟨l.classical,l.lower,l.slots,z.parity⟩

end KSVacuum.Haar.Forest.Rect.Mesh
