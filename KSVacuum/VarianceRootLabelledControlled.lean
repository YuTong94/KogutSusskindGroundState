import KSVacuum.VarianceRootLabelledExtraction

/-!
# Uniform tree-tensor summability with the same exponent on both grids
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow Perturbed.Variance.Roots
variable {n m l L d : ℕ} (v : Energy.Lattice)
variable [NeZero n] [NeZero m] [NeZero l]
  (F : Energy.Lattice → (Edge n m l → Color) → ℝ)
  (q : Slots d) {α B : ℝ}

def flatTreePrice (α B : ℝ) (d : ℕ) := exp α * B * reachPrice α d

theorem flat_tree_controlled (s : FitsWindow n m l L) (p : 0 < α) (hd : 0 < d)
    (h : ∀ v, Labelled (Grid.torus n m l) parentSite (2*α) d B 0 (project n m l v)
      ∅ (F v ∘ bundleParent n m l)) :
    Controlled (jetTensor (treePick n m l L) F d) α (flatTreePrice α B d) := by
  intro v
  refine ⟨treeJet_summable v L F d α,?_⟩
  let M := fun j : Fin d → Label n m l => exp (-α * reachLabel (project n m l v) j)
  have b := (h v).price
  calc
    _ = ∑ q ∈ slotLists v L d, weight α v q * |jetTensor (treePick n m l L) F d v q| := by
      apply tsum_eq_sum
      intro q hq
      have z : jetTensor (treePick n m l L) F d v q = 0 :=
        Classical.byContradiction fun y => hq (tensor_slots v L F d q y).1
      rw [z,abs_zero,mul_zero]
    _ ≤ ∑ q ∈ slotLists v L d, exp α * B * M (slotLabels n m l q) :=
      sum_le_sum fun q _ => flat_tree_weight v F q s p hd (h v)
    _ = exp α * B * ∑ j ∈ (slotLists v L d).image (slotLabels n m l), M j := by
      rw [sum_image (slotLabels_injective v s),mul_sum]
    _ ≤ exp α * B * ∑ j, M j := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)) (by positivity)
    _ ≤ flatTreePrice α B d := mul_le_mul_of_nonneg_left
      (reach_sum (project n m l v) p hd) (by positivity)

end KSVacuum.Haar.Forest.Rect.Mesh
