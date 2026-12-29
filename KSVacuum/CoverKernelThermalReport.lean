import KSVacuum.CoverKernelThermalTests
import KSVacuum.CoverKernelThermalResolved
import KSVacuum.CoverKernelFineReport
import KSVacuum.RegularActionLevel
import KSVacuum.VarianceSymmetryParityActivity
import KSVacuum.RootedJetGridInvariant

/-!
# Gauge invariance and terminal tests after converting all spatial and time indices
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Slices

open Physical Mesh TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven.Slab.Elliptic Uneven.Slab

open Weak.TerminalChart
variable {N T L n : ℕ} [NeZero N] [NeZero T] (h : N = L) (f : T = n)
  (hl : 0 < L) (U : Terminal L n) (g : Vertex L n → GroupQ)

theorem report_frame : ∃ H : Vert N N T → GroupQ,
    (report h f).symm (act hl U g) = changeFrame ((report h f).symm U) H := by
  subst L n
  exact ⟨g ∘ vertex,Weak.TerminalChart.frame hl U g⟩

theorem report_test {b : ℝ} (p : 0 < b) (Ω : GroupQ)
    (z : Weak.Coordinates.Space hl (Fin n)) :
    Round ((report h f).symm (edge hl Ω z)) (threshold 1 b) ↔
      (∀ j v, roundDistance (plaquette (expLinks (Weak.Coordinates.spatial hl z j) 1) v) ≤ b^Weak.η) ∧
      (∀ j v i, roundDistance (Weak.mixedFace (expLinks (Weak.Coordinates.spatial hl z j) 1)
        (expLinks (Weak.Coordinates.spatial hl z (finRotate n j)) 1)
        (Weak.timeExp (Weak.Coordinates.temporal hl z j) (Weak.TerminalChart.twist Ω j)) v i)
          ≤ b^Weak.η) := by
  subst L n
  exact edge_tests hl p Ω z

variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A : ℝ}
  {V : GridLevel X Y c B β} {G : Entries}

theorem energy_frame (t : V.TraceData) (v : V.Invariant G)
    (p : 0 < α) (a : Series.Admissible G α A) (b : ℝ)
    (U : V.Links) (H : Vert V.N V.M V.T → GroupQ) :
    V.energy G b (changeFrame U H) = V.energy G b U := by
  have e := activity_invariant t.assignment t.positive a p v.classical v.lower b U H
  change historyExp (-V.energy G b (changeFrame U H)) = historyExp (-V.energy G b U) at e
  exact le_antisymm (neg_le_neg_iff.mp (historyExp_le.mp e.ge))
    (neg_le_neg_iff.mp (historyExp_le.mp e.le))

end KSVacuum.Haar.Forest.Rect.Slices
