import KSVacuum.VarianceSymmetryTree

/-!
# Evaluation of a lifted Taylor tensor is the normalized diagonal Fréchet jet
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

/-- The chart and the sampled field can have different periods. Each lifted
slot contributes the angle of its based tree loop in the sampled field. -/
def boxAngles (n m l : ℕ) (v : Energy.Lattice) (L : ℕ) (W : Edge N M T → GroupQ) :
    Edge n m l → Color :=
  ∑ q ∈ slotWindow v L ×ˢ (univ : Finset (Fin 3)),
    component v W q • insertColour (treePick n m l L v q.1) (axis q.2)

theorem boxAngles_eq :
    boxAngles n m l v L W = ∑ e ∈ slotWindow v L,
      insertColour (treePick n m l L v e)
        (chi (project N M T v) (displace v (Energy.Flow.origin e)) e.2.1 W) := by
  rw [boxAngles,Finset.sum_product]
  exact sum_congr rfl fun e _ => insert_expansion _ _

variable [NeZero n] [NeZero m] [NeZero l]
  (F : Energy.Lattice → (Edge n m l → Color) → ℝ) (d : ℕ)

theorem treeJet_finite :
    evaluate (jetTensor (treePick n m l L) F d) v W =
      ∑ q ∈ slotLists v L d, Series.contribution (jetTensor (treePick n m l L) F d) v W q := by
  apply tsum_eq_sum
  intro q h
  have a : jetTensor (treePick n m l L) F d v q = 0 :=
    Classical.byContradiction fun u => h (tensor_slots v L F d q u).1
  rw [Series.contribution,a,zero_mul]

theorem treeJet_evaluate :
    evaluate (jetTensor (treePick n m l L) F d) v W =
      iteratedFDeriv ℝ d (F v) 0 (fun _ => boxAngles n m l v L W) / (d.factorial : ℝ) := by
  let D := iteratedFDeriv ℝ d (F v) 0
  have u := D.map_sum_finset (α := fun _ => TreeChart.Series.Slot)
    (fun _ q => component v W q • insertColour (treePick n m l L v q.1) (axis q.2))
    (fun _ => slotWindow v L ×ˢ (univ : Finset (Fin 3)))
  rw [treeJet_finite,boxAngles,u,Finset.sum_div]
  refine sum_congr rfl fun q _ => ?_
  rw [D.map_smul_univ (fun i => component v W (q i))
    (fun i => insertColour (treePick n m l L v (q i).1) (axis (q i).2)),smul_eq_mul]
  simp only [Series.contribution,monomial,jetTensor,D]
  ring

end KSVacuum.Haar.Forest.Rect.Mesh
