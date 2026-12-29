import KSVacuum.VarianceSymmetryProjection
import KSVacuum.VarianceSymmetryEvaluation

/-!
# Reading independent link angles in a chart and following their common adjoint action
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

theorem boxAngles_frame (H : Vert N M T → GroupQ) :
    boxAngles n m l v L (changeFrame W H) =
      simultaneous (H (project N M T v))⁻¹ (boxAngles n m l v L W) := by
  rw [boxAngles_eq,boxAngles_eq,map_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [turn_chi,insert_rotation]

theorem boxAngles_zero (i : Edge n m l) (h : ∀ e, treePick n m l L v e ≠ some i) :
    boxAngles n m l v L W i = 0 := by
  rw [boxAngles_eq,Finset.sum_apply]
  exact sum_eq_zero fun e _ => by rw [insertColour,ite_eq_right (h e)]

variable (a : 2*L < n) (b : 2*L < m) (c : 2*L < l)
include a b c

theorem boxAngles_link (e : Index) (he : Series.distance v e ≤ L) :
    boxAngles n m l v L W (linkAt n m l e) =
      chi (project N M T v) (displace v (Energy.Flow.origin e)) e.2.1 W := by
  rw [boxAngles_eq,Finset.sum_apply,sum_eq_single_of_mem e (slot_of_distance v L e he)]
  · by_cases q : TreeEdge (displace v (Energy.Flow.origin e)) e.2.1
    · rw [zero_tree _ _ _ _ q]
      simp [insertColour]
    simp [insertColour,treePick,he,q,linkAt]
  intro f hf g
  have u : treePick n m l L v f ≠ some (linkAt n m l e) := by
    intro z
    unfold treePick at z
    split at z
    · exact g (linkAt_injective v L a b c hf (slot_of_distance v L e he) (Option.some.inj z))
    contradiction
  rw [insertColour,ite_eq_right u]

end KSVacuum.Haar.Forest.Rect.Mesh
