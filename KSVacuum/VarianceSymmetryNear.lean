import KSVacuum.VarianceSymmetryTiling
import KSVacuum.RectHessianDistance

/-!
# A quotient of periodic grids is a metric projection with exact shortest lifts
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open TreeChart Hessian
variable {n m l N M T R : ℕ}
namespace ParentTiling
variable (h : ParentTiling n m l N M T)

theorem vertex_arrive (i : Vert N M T) (z : Fin 3 → ℤ) :
    h.vertex (arrive i z) = arrive (h.vertex i) z := by
  simp only [arrive,offsetAt,move_t,move_y,move_x,vertex,map_add,map_intCast]

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

theorem dist (i j : Vert N M T) :
    (Grid.torus n m l).dist (h.vertex i) (h.vertex j) ≤ (Grid.torus N M T).dist i j := by
  apply (torus_iff ..).mpr
  have e := relative_short i j ((torus_iff ..).mp le_rfl)
  have t := arrive_near (h.vertex i) _ e
  rwa [← h.vertex_arrive,arrives] at t

theorem distance (i j : Vert N M T) :
    (Grid.torus n m l).d (h.vertex i) (h.vertex j) ≤ (Grid.torus N M T).d i j :=
  Nat.cast_le.mpr (h.dist i j)

theorem lift_dist (i : Vert N M T) (x : Vert n m l) :
    ∃ j, h.vertex j = x ∧ (Grid.torus N M T).dist i j ≤ (Grid.torus n m l).dist (h.vertex i) x := by
  refine ⟨arrive i (relative (h.vertex i) x),?_,?_⟩
  · rw [h.vertex_arrive,arrives]
  exact (torus_iff ..).mpr (arrive_near i _ (relative_short _ _ ((torus_iff ..).mp le_rfl)))

theorem lift_near (i : Vert N M T) (x : Vert n m l) :
    ∃ j, h.vertex j = x ∧ (Grid.torus N M T).d i j ≤ (Grid.torus n m l).d (h.vertex i) x := by
  obtain ⟨j,a,b⟩ := h.lift_dist i x
  exact ⟨j,a,Nat.cast_le.mpr b⟩

theorem local_relative (i j : Vert N M T) (p : FitsWindow n m l R)
    (a : (Grid.torus N M T).dist i j ≤ R) :
    relative (h.vertex i) (h.vertex j) = relative i j := by
  have s := relative_short i j ((torus_iff ..).mp a)
  have t := relative_inverse (h.vertex i) _ p (fun c => (s c).trans (Nat.le_succ R))
  rwa [← h.vertex_arrive,arrives] at t

theorem local_unique (i j k : Vert N M T) (p : FitsWindow n m l R)
    (a : (Grid.torus N M T).dist i j ≤ R) (b : (Grid.torus N M T).dist i k ≤ R)
    (q : h.vertex j = h.vertex k) : j = k := by
  have t := h.local_relative i j p a
  rw [q,h.local_relative i k p b] at t
  rw [← arrives i j,← t,arrives]

end ParentTiling

end KSVacuum.Haar.Forest.Rect.Mesh
