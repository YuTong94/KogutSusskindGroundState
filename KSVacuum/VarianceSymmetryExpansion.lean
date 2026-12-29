import KSVacuum.VarianceSymmetryEvaluation
import KSVacuum.VarianceSymmetryRemainder

/-!
# Finite tensor sums and quantitative Taylor estimates on the nontree box
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {n m l : ℕ}
variable {N M T : ℕ} (v : Energy.Lattice) (L : ℕ) (W : Edge N M T → GroupQ)
variable [NeZero n] [NeZero m] [NeZero l]
  (F : Energy.Lattice → (Edge n m l → Color) → ℝ) (r : ℕ) {C : ℝ}

def boxTaylor (F : Energy.Lattice → (Edge n m l → Color) → ℝ)
    (L r : ℕ) (v : Energy.Lattice) (W : Edge N M T → GroupQ) :=
  ∑ d ∈ range (r+1), evaluate (jetTensor (treePick n m l L) F d) v W

theorem boxTaylor_eq :
    boxTaylor F L r v W = directionalSum (F v) r (boxAngles n m l v L W) :=
  sum_congr rfl fun d _ => treeJet_evaluate v L W F d

theorem boxTaylor_remainder (h : ContDiffAt ℝ r (F v) 0)
    (s : ContDiffOn ℝ (r+1)
      (fun t : ℝ => F v (t • boxAngles n m l v L W)) (Set.Icc 0 1))
    (b : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      |iteratedDeriv (r+1) (fun u : ℝ => F v (u • boxAngles n m l v L W)) t| ≤ C) :
    |F v (boxAngles n m l v L W) - boxTaylor F L r v W| ≤ C / ((r+1).factorial : ℝ) := by
  rw [boxTaylor_eq]
  exact line_remainder _ h s b

theorem boxTaylor_segment
    (p : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ContDiffAt ℝ (r+1) (F v) (t • boxAngles n m l v L W))
    (b : ∀ t ∈ Set.Ioo (0:ℝ) 1, |iteratedFDeriv ℝ (r+1) (F v) (t • boxAngles n m l v L W)
      (fun _ => boxAngles n m l v L W)| ≤ C) :
    |F v (boxAngles n m l v L W) - boxTaylor F L r v W| ≤ C / ((r+1).factorial : ℝ) := by
  rw [boxTaylor_eq]
  exact segment_remainder _ p b

end KSVacuum.Haar.Forest.Rect.Mesh
