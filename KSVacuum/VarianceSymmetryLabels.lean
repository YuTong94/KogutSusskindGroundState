import KSVacuum.VarianceSymmetryLift
import KSVacuum.RectInfluenceEnvelope

/-!
# Lifting finite derivative labels and controlling the displacement of both endpoints
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {n m l L d : ℕ} (v : Energy.Lattice)

def slotLabels (n m l : ℕ) (q : Slots d) : Fin d → Label n m l :=
  fun i => (linkAt n m l (q i).1,(q i).2)

variable (p : FitsWindow n m l L)
include p

theorem slotLabels_injective :
    Set.InjOn (slotLabels n m l) (slotLists v L d : Set (Slots d)) := by
  intro q hq q' hq' h
  change q ∈ slotLists v L d at hq
  change q' ∈ slotLists v L d at hq'
  unfold slotLists at hq hq'
  have b := linkAt_injective (n := n) (m := m) (l := l) v L
    (by unfold FitsWindow at p; omega) (by unfold FitsWindow at p; omega)
    (by unfold FitsWindow at p; omega)
  funext i
  have a := congrFun h i
  have a₂ := congrArg Prod.snd a
  exact Prod.ext (b (mem_product.mp (Fintype.mem_piFinset.mp hq i)).1
    (mem_product.mp (Fintype.mem_piFinset.mp hq' i)).1 (congrArg Prod.fst a)) a₂

variable [NeZero n] [NeZero m] [NeZero l]

theorem lift_distance (e : Index) (a : Fin 3) (h : Series.distance v e ≤ L) :
    Series.distance v e ≤ labelDist (project n m l v) (linkAt n m l e,a) + 1 := by
  let s := labelDist (project n m l v) (linkAt n m l e,a)
  by_cases t : L ≤ s+1
  · exact h.trans t
  have b : s+1 ≤ L := by omega
  have u : Near s (project n m l v) (linkAt n m l e).1 := (torus_iff ..).mp le_rfl
  obtain ⟨x,y⟩ := window_lift v (p.mono b) (linkAt n m l e)
    ⟨u.mono (Nat.le_succ s),u.trans (near_tip _)⟩
  have z := linkAt_injective (n := n) (m := m) (l := l) v L
    (by unfold FitsWindow at p; omega) (by unfold FitsWindow at p; omega)
    (by unfold FitsWindow at p; omega)
    (slot_of_distance v L _ (y.trans b)) (slot_of_distance v L e h) x
  rwa [z] at y

theorem slotLabels_reach (q : Slots d) (h : reach v q ≤ L) :
    reach v q ≤ reachLabel (project n m l v) (slotLabels n m l q) + 1 := by
  apply Finset.sup_le
  intro i _
  have b : Series.distance v (q i).1 ≤ reach v q :=
    Finset.le_sup (f := fun i => Series.distance v (q i).1) (mem_univ i)
  exact (lift_distance v p (q i).1 (q i).2 (b.trans h)).trans
    (Nat.succ_le_succ (label_le (project n m l v) (slotLabels n m l q) i))

end KSVacuum.Haar.Forest.Rect.Mesh
