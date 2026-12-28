import KSVacuum.HessianCoercivity
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Periodic distance and uniform counts on a cycle
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable {R : ℝ} {w : J → I → ℝ}

namespace Grid
variable {n m l r : ℕ} [NeZero n] [NeZero m] [NeZero l]

def cycle (n : ℕ) : Grid (ZMod n) where
  dist x y := (x-y).valMinAbs.natAbs
  self i := by simp
  sym i j := by rw [← neg_sub j i,ZMod.natAbs_valMinAbs_neg]
  triangle i j k := by
    have q := (ZMod.natAbs_valMinAbs_add_le (i-j) (j-k)).trans (Int.natAbs_add_le _ _)
    rwa [sub_add_sub_cancel] at q

theorem cycle_upper (x : ZMod n) (r : ℕ) :
    ((cycle n).ball (r:ℝ) x).card ≤ min n (2*r) := by
  apply le_min
  · exact (card_le_univ _).trans_eq (ZMod.card n)
  apply le_trans (b:=(Icc (-(r:ℤ)) ((r:ℤ)-1)).card)
  · apply card_le_card_of_injOn (fun y : ZMod n => (y-x).valMinAbs)
    · intro y hy
      have e : ((y-x).valMinAbs.natAbs:ℝ) < r := (mem_filter.mp hy).2
      have h : (y-x).valMinAbs.natAbs < r := by exact_mod_cast e
      apply mem_Icc.mpr
      dsimp only
      omega
    intro y _ z _ e
    have h := congrArg (fun t : ℤ => (t:ZMod n)) e
    simpa using h
  rw [Int.card_Icc]
  omega

theorem cycle_lower (x : ZMod n) (r : ℕ) :
    min (n/2+1) r ≤ ((cycle n).ball (r:ℝ) x).card := by
  let b := min (n/2+1) r
  have e (j : ℕ) (hj : j ∈ Finset.range b) :
      ((j:ZMod n) + x - x).valMinAbs = j := by
    rw [add_sub_cancel_right,ZMod.valMinAbs_natCast_of_le_half]
    have u := mem_range.mp hj
    unfold b at u
    omega
  rw [← card_range (min (n/2+1) r)]
  apply card_le_card_of_injOn (fun j : ℕ => (j:ZMod n) + x)
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change ((((i:ZMod n)+x-x).valMinAbs.natAbs):ℝ) < r
    rw [e _ hi,Int.natAbs_natCast]
    exact_mod_cast (lt_min_iff.mp (mem_range.mp hi)).2
  intro i hi j hj q
  dsimp only at q
  have z := e _ hi
  rw [q,e _ hj] at z
  omega

theorem cycle_doubling (n : ℕ) [NeZero n] (r : ℕ) :
    (cycle n).Doubling (2*(r:ℝ)) 4 := by
  intro i
  rw [show 2*(r:ℝ)/2 = r by ring,show 2*(r:ℝ) = ((2*r:ℕ):ℝ) by push_cast; rfl]
  unfold count
  have a := cycle_upper i (2*r)
  have b := cycle_lower i r
  exact_mod_cast (show ((cycle n).ball ((2*r:ℕ):ℝ) i).card ≤
    4*((cycle n).ball (r:ℝ) i).card by omega)

end Grid
end KSVacuum.Hessian
