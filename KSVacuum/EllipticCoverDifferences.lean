import KSVacuum.EllipticCoverDerivative

/-!
# Periodic extensions commute with forward and adjoint differences
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

variable {a : Fin 3} {U : PlaneC} {c H : ℝ} {V : Coeff}

def shift (a : Fin 3) (h : ℤ) (U : PlaneC) (x y : ℤ) :=
  if a = 0 then U (x+h) y else U x (y+h)

def diff (k : ℕ) (a : Fin 3) (h : ℤ) (U : PlaneC) (x y : ℤ) :=
  (k:ℂ) * (shift a h U x y - U x y)

def spin (k : ℕ) (a : Fin 3) (U : PlaneC) : PlaneC :=
  if a = 0 then -(diff k 1 (-1) U) else diff k 0 (-1) U

theorem periodic_diff (w : a ≠ 2) (k : ℕ) (v : Nodes N) :
    diff k a 1 (Walk.periodic v) = Walk.periodic (difference k a N v) := by
  funext x y
  fin_cases a
  · simp only [diff,shift,Fin.zero_eta,ite_true,Walk.periodic,Int.cast_add,Int.cast_one]
    rfl
  · simp [diff,shift,Walk.periodic]
    rfl
  exact (w rfl).elim

variable [NeZero N]

theorem periodic_back (w : a ≠ 2) (k : ℕ) (v : Nodes N) :
    diff k a (-1) (Walk.periodic v) = Walk.periodic (adjoint (difference k a N) v) := by
  funext x y
  fin_cases a
  · simp [diff,shift,Walk.periodic,minus_x,sub_eq_add_neg]
  · simp [diff,shift,Walk.periodic,minus_y,sub_eq_add_neg]
  exact (w rfl).elim

theorem periodic_spin (w : a ≠ 2) (k : ℕ) (v : Nodes N) :
    spin k a (Walk.periodic v) = Walk.periodic (rotate k a N v) := by
  unfold spin
  rw [periodic_back (by decide : (1:Fin 3) ≠ 2),periodic_back (by decide : (0:Fin 3) ≠ 2)]
  fin_cases a
  · simp [rotate_x]
    rfl
  · simp [rotate_y]
  exact (w rfl).elim

omit [NeZero N]

theorem periodic_add (v u : Nodes N) :
    Walk.periodic v + Walk.periodic u = Walk.periodic (v+u) := rfl

theorem periodic_sub (v u : Nodes N) :
    Walk.periodic v - Walk.periodic u = Walk.periodic (v-u) := rfl

theorem periodic_smul (a : ℂ) (v : Nodes N) :
    a • Walk.periodic v = Walk.periodic (a • v) := rfl

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
