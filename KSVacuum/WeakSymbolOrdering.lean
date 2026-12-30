import KSVacuum.CoverKernelLayerBlocks
import KSVacuum.WeakQuotientActual
import KSVacuum.WeakQuotientCounts

/-!
# A single ordering for the quotient Jacobian and the coloured kernel
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan

open Uneven.Slab.Elliptic Exhaustion Energy.Flow
open Weak.Gaussian.Cells CircleLog CircleLog.Probe TreeChart

namespace FreeStep
open MeasureTheory QuotientVolume QuotientVolume.Torus
open scoped ENNReal
variable (s : FreeStep) (e : 2 ∣ s.parent) {k : ℕ} (hk : 0 < k)
  [NeZero s.child] [NeZero s.parent] [NeZero s.pitch] [NeZero (s.parentClock k)]

abbrev Entries (s : FreeStep) (k : ℕ) := Space (Fin s.size) (k*s.cells) × Fin 3

/-- Order the actual residual links by the two-layer free slot, cell
index and colour, using one numbering on both circles. -/
def ordering : s.Entries k ≃ Aligned.FreeSlots (s.geometry e hk) :=
  (((Weak.Gaussian.Cells.labels (s.pair_tiles e hk) (s.pairs (k := k))).trans
    (numbers (s.numbering (s.pairMesh e)) _)).symm).prodCongr (Equiv.refl _)

theorem ordering_apply (z : s.Entries k → ℝ) (i : (s.geometry e hk).Residual) (a : Fin 3) :
    z ((s.ordering e hk).symm (i,a)) =
      pull (s.numbering (s.pairMesh e)) z
        (Weak.Gaussian.Cells.labels (s.pair_tiles e hk) (s.pairs (k := k)) i,a) := rfl

def chart (Ω : GroupQ) :
    Circle.Angles s.child_pos (s.childClock k) ≃ᵐ
      Circle.Angles s.pos (s.parentClock k) × (s.Entries k → ℝ) :=
  (s.geometry_aligned e hk).quotient Ω (s.ordering e hk) (s.time_knots e hk)

theorem chart_law (Ω : GroupQ) :
    MeasurePreserving (s.chart e hk Ω) MeasureTheory.volume
      (ENNReal.ofReal (s.jac^(k*s.cells)) • MeasureTheory.volume.prod MeasureTheory.volume) := by
  have b := (s.geometry_aligned e hk).quotient_law Ω (s.ordering e hk) (s.time_knots e hk)
  rw [s.stars (s.geometry e hk)] at b
  rw [jac,← pow_mul,show 24*s.parent^2*(k*s.cells) = 24*(k*s.cells*s.parent^2) by ring]
  exact b

end FreeStep

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan
