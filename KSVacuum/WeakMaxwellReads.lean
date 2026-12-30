import KSVacuum.WeakMaxwellTransport

/-!
# Ordered cover words reduce to the finite torus loop, with endpoint transport
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow

variable (u v : Energy.Lattice) (e : Index) (i : Fin 3)

variable {N M T : ℕ} {A : Index → ℍ} {H : Energy.Lattice → GroupQ} {U : Edge N M T → GroupQ}
  (h : ∀ j, Tracks H (origin j) (Energy.Flow.tip j) [A j]
    (U (project N M T (origin j),j.2.1)))

include h

theorem tracks_ray (d : ℕ) : Tracks H u (hop u i d) (ray A u i d)
    (segment U (project N M T u) i d) := by
  induction d generalizing u with
  | zero =>
    rw [Nat.cast_zero,hop_zero]
    exact Tracks.nil H u
  | succ d ih =>
    have b := ih (hop u i 1)
    rw [hop_add,add_comm,hop_project,shift_one] at b
    rw [Nat.cast_succ]
    exact (h (u.1,i,u.2)).join b

theorem tracks_signed (d : ℤ) : Tracks H u (hop u i d) (signedRay A u i d)
    (walk U (project N M T u) i d) := by
  cases d with
  | ofNat d => exact tracks_ray u i h d
  | negSucc d =>
    have b := (tracks_ray (hop u i (.negSucc d)) i h (d+1)).reverse
    rw [hop_add,show Int.negSucc d + ((d+1:ℕ):ℤ) = 0 by omega,hop_zero,hop_project] at b
    exact b

theorem tracks_branch : Tracks H v u (branch A v u)
    (ordered (project N M T v) (displace v u) U) := by
  have a := tracks_signed v 0 h (u.2.1-v.2.1)
  have b := tracks_signed (v.1,u.2.1,v.2.2) 1 h (u.2.2-v.2.2)
  have c := tracks_signed (v.1,u.2) 2 h (u.1-v.1)
  rw [show hop v 0 (u.2.1-v.2.1) = (v.1,u.2.1,v.2.2) by simp [hop]] at a
  rw [show hop (v.1,u.2.1,v.2.2) 1 (u.2.2-v.2.2) = (v.1,u.2) by simp [hop]] at b
  rw [show hop (v.1,u.2) 2 (u.1-v.1) = u by simp [hop]] at c
  simpa [branch,ordered,connector,offsetAt,move_y,move_x,displace,project] using (a.join b).join c

theorem tracks_loop : Tracks H v v (route A v e)
    (loop U (project N M T v) (displace v (origin e)) e.2.1) := by
  rw [loop,project_eq,at_tip]
  exact ((tracks_branch (origin e) v h).join (h e)).join
    (tracks_branch (Energy.Flow.tip e) v h).reverse

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
