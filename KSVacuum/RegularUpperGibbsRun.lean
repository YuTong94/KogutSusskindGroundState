import KSVacuum.RegularUpperGibbsRetained
import KSVacuum.CoverKernelCompactRetain

/-!
# Exact Gibbs representation of the retained kernel at every step of a rectangular run
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace GridRun.HistorySteps

variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A ρ : ℝ}
  {t : GridRun X Y c B β n} {scale scalar price : ℕ → ℝ} {G : ℕ → Entries}
  (s : t.HistorySteps α A ρ scale G scalar price)
  {i : ℕ} (hi : i < n) {y : (t.level (i+1)).Links}

theorem gibbs_retain (a : y ∈ (t.level (i+1)).good ρ (scale (i+1))) (hz : 0 < scale i)
    {D : Neumann.Box (t.move i hi).P.Scalar} {Q : Neumann.Potential (t.move i hi).P.Scalar}
    (d : D.carrier = (t.move i hi).fullCube α A)
    (e : Set.EqOn Q.U ((t.move i hi).P.effective (t.move i hi).w
      (t.level i).D (G i) (scale i) y) D.carrier) :
    MeasurePreserving (Band.localField (t.move i hi).P (t.move i hi).w y)
      (((D.law ((scale i)⁻¹ • Q.U)).restrict
        ((t.move i hi).P.tube (t.move i hi).w y (threshold ρ (scale i)))).prod
        (product probability (t.move i hi).P.Internal)) (s.retain hi y) := by
  rw [s.spacing i hi] at a
  exact (s.step i hi).gibbs_retained a hz d e

end GridRun.HistorySteps

end KSVacuum.Haar.Forest.Rect.Mesh
