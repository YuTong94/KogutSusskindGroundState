import KSVacuum.RootedJetGridInvariant
import KSVacuum.VarianceRootLabelledLeading

/-!
# Fixed-exponent estimates on arbitrary finite copies pass to every cover entry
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

namespace GridMove

def replicaEntries (α A : ℝ) (G : Entries) : ℕ → Entries :=
  h.P.replicatedJets h.w α A (rateOf β) (matrixPrice B β) B U.D G

def Slow (α : ℝ) : Prop :=
  α ≤ flatExponent h.w (rateOf β) (matrixPrice B β) B

include p sz u a

theorem replica_limit :
    EntryLimit atTop (h.replicaEntries α A G)
      (h.P.coverEntries h.w α A (rateOf β) (matrixPrice B β) B U.D G) := by
  have t := h.step.input
  exact (h.P.physical_limits h.w a p (t.exponent h.P) u.classical u.lower
    t.grids.child.east.toRepeats t.grids.child.north.toRepeats t.cover t.aspect
    (t.assignment h.P U.D) t.rate.positive sz u.period.classical u.period.lower one_pos le_rfl).1

include hr in
theorem from_copies
    (v : ∀ᶠ i in atTop, Controlled (h.replicaEntries α A G i j r) α K) :
    Controlled (h.output α A G j r) α K := by
  obtain ⟨e,f⟩ := row_mem.mp hr
  exact parity_controlled (controlled_limit v (h.replica_limit p sz u a j r e f))

include hr in
theorem change_budget
    (e : h.replicaEntries α A G =ᶠ[atTop] h.replicaEntries α H G)
    (v : ∀ᶠ i in atTop, Controlled (h.replicaEntries α H G i j r) α K) :
    Controlled (h.output α A G j r) α K :=
  h.from_copies p sz u a hr (by
    filter_upwards [e,v] with i ei vi
    rw [ei]
    exact vi)

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh
