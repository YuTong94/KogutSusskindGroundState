import KSVacuum.RootedJetGridLevel

/-!
# A tower witness which retains the final axes of a span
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

def GridLevel.Witness (U V : GridLevel X Y c B β) (R : CoverTransfer) :=
  ∃ Z : LiftTower U.N U.M U.T V.N V.M V.T, Z.PhysicalSpan V.family R

include p b sz

theorem GridMove.witness : U.Witness V (h.transfer α A) :=
  ⟨h.tower p b sz,h.step.physicalSpan h.P h.w (p := p) (lγ := h.step.input.exponent h.P) (cells := h.step.input.assignment h.P U.D) (size := sz) (pA := b)⟩

theorem GridMove.extend {R : CoverTransfer} (a : W.Witness U R) :
    W.Witness V (R.combine (h.transfer α A)) := by
  obtain ⟨Z,t⟩ := a
  exact ⟨Z.thenLift (h.tower p b sz),h.step.extendSpan h.P h.w (p := p) (lγ := h.step.input.exponent h.P) (cells := h.step.input.assignment h.P U.D) (size := sz) (pA := b) t⟩

omit p b sz in
theorem GridLevel.Witness.control {R : CoverTransfer} (a : U.Witness V R)
    (v : 0 < μ) (q : μ ≤ β/2/2/2) (z : rowBase (PeriodicGrid.cost29 B β) μ ≤ C) (u : 9 ≤ C) :
    R.Control C μ := by
  obtain ⟨_,m⟩ := a
  exact m.control v q z u

end KSVacuum.Haar.Forest.Rect.Mesh
