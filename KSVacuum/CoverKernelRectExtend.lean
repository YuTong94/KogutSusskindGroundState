import KSVacuum.CoverKernelRectPlan
import KSVacuum.RegularUpperTileCuts

/-!
# Extending a finite tile word by alternating reflections on the integer cover
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace MicroSlice.Tile.Local.Cuts
variable {k A a : ℕ} (P : Cuts k A a)

def side (i j : ℤ) := if Even i then P.t j else (A:ℤ)+1 - P.t (a+1-j)

theorem side_zero (i : ℤ) : P.side i 0 = 0 := by
  unfold side
  split <;> simp [P.zero,P.end_eq]

theorem side_end (i : ℤ) : P.side i ((a:ℤ)+1) = (A:ℤ)+1 := by
  unfold side
  split <;> simp [P.zero,P.end_eq]

theorem side_step (i j : ℤ) :
    (k:ℤ) ≤ P.side i (j+1) - P.side i j ∧ P.side i (j+1) - P.side i j ≤ (k:ℤ)+1 := by
  unfold side
  split
  · exact P.span j
  have h := P.span (a+1-(j+1))
  rw [show (a:ℤ)+1-(j+1)+1 = a+1-j by omega] at h
  omega

def mirrored (x : ℤ) :=
  (x / ((a:ℤ)+1)) * (A+1) + P.side (x / ((a:ℤ)+1)) (x % ((a:ℤ)+1))

theorem mirrored_inside (i j : ℤ) (b : 0 ≤ j) (u : j < (a:ℤ)+1) :
    P.mirrored (i*(a+1)+j) = i*(A+1)+P.side i j := by
  rw [mirrored,add_comm (i*_),Int.add_mul_ediv_right _ _ (by omega),
    Int.ediv_eq_zero_of_lt b u,zero_add,Int.add_mul_emod_self_right,Int.emod_eq_of_lt b u]

theorem mirrored_closed (i j : ℤ) (b : 0 ≤ j) (u : j ≤ (a:ℤ)+1) :
    P.mirrored (i*(a+1)+j) = i*(A+1)+P.side i j := by
  rcases u.eq_or_lt with e|h
  · rw [e,P.side_end,show i*((a:ℤ)+1)+(a+1) = (i+1)*(a+1)+0 by ring,
      P.mirrored_inside _ _ le_rfl (by omega),P.side_zero]
    ring
  exact P.mirrored_inside i j b h

theorem integer_cell (a : ℕ) (x : ℤ) :
    ∃ i j : ℤ, 0 ≤ j ∧ j < (a:ℤ)+1 ∧ x = i*(a+1)+j :=
  ⟨x / (a+1),x % (a+1),Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega),
    by rw [add_comm,mul_comm (_ / _),Int.emod_add_mul_ediv]⟩

def reflectedWord (h : 100 ≤ k) : Pattern k where
  large := h
  p := P.mirrored
  step x := by
    obtain ⟨i,j,b,u,rfl⟩ := integer_cell a x
    rw [add_assoc,P.mirrored_closed i (j+1) (by omega) (by omega),P.mirrored_inside i j b u]
    have t := P.side_step i j
    omega

end MicroSlice.Tile.Local.Cuts

end KSVacuum.Haar.Forest.Rect.Mesh
