import KSVacuum.RootedJetFibres
import KSVacuum.VarianceSymmetryReplica

/-!
# Compatible parent and child translations of the rectangular knot sequences
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized
open Uneven
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
open scoped Quaternion
variable {k n m l N M T : ℕ} {P : Mesh k N M T n m l}
  {u z : Energy.Lattice}

structure TimeMove (P : Mesh k N M T n m l) (u z : Energy.Lattice) : Prop where
  east : ∀ x, P.east.axis.t (x+u.2.1) = P.east.axis.t x + z.2.1
  north : ∀ x, P.north.axis.t (x+u.2.2) = P.north.axis.t x + z.2.2
  time : ∀ x, P.time.axis.t (x+u.1) = P.time.axis.t x + z.1

private theorem full_period {f : ℤ → ℤ} {p q : ℤ} (h : ∀ x, f (x+p) = f x + q)
    (r x : ℤ) : f (x+r*p) = f x + r*q := by
  induction r using Int.induction_on with
  | zero => simp
  | succ r ih => rw [add_mul,one_mul,←add_assoc,h,ih,add_mul,one_mul,add_assoc]
  | pred r ih =>
    have a := h (x+(-(r:ℤ)-1)*p)
    rw [show x+(-(r:ℤ)-1)*p+p = x+(-(r:ℤ))*p by ring,ih] at a
    linarith only [a]

/-- One unit of parent time corresponds to k units of child time. Both
independent spatial words can be translated by any integer period. -/
theorem time_move (P : Mesh k N M T n m l)
    (e : ∀ x, P.time.axis.t x = x*k) (s : Energy.Lattice) :
    TimeMove P (Energy.stride 1 n m s) (Energy.stride k N M s) :=
  ⟨full_period P.east.periodic.knot s.2.1,full_period P.north.periodic.knot s.2.2,
    fun x => by simp [Energy.stride,e,add_mul]⟩

theorem TimeMove.replica (a : TimeMove P u z) (i : ℕ) :
    TimeMove (P.replica i) u z := ⟨a.east,a.north,a.time⟩

private theorem moving_cell {g : AxisMap k} {p q : ℤ} (h : ∀ x, g.t (x+p) = g.t x + q)
    (x : ℤ) : g.cell (x+q) = g.cell x + p := by
  obtain ⟨l,r⟩ := g.cell_spec x
  apply g.cell_eq
  · rw [h]
    exact add_le_add_left l _
  rw [add_right_comm,h]
  exact add_lt_add_left r _

theorem TimeMove.owner (a : TimeMove P u z) (x : Energy.Lattice) :
    P.coverOwner (x+z) = P.coverOwner x + u :=
  Prod.ext (moving_cell a.time x.1)
    (Prod.ext (moving_cell a.east x.2.1) (moving_cell a.north x.2.2))

theorem TimeMove.children (a : TimeMove P u z) (x y : Energy.Lattice) :
    x+z ∈ P.coverChildren (y+u) ↔ x ∈ P.coverChildren y := by
  rw [P.coverChildren_mem,a.owner,P.coverChildren_mem,add_left_inj]

end KSVacuum.Haar.Forest.Rect.Mesh
