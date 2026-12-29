import KSVacuum.CoverKernelSection

/-!
# The three-dimensional period lattice and genuine lifts of labels
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets

variable {I : Type} {n m l r : ℕ}


abbrev Sheet := ℤ × ℤ × ℤ
abbrev Lift (I : Type) := I × Sheet

def quotient (I : Type) : Period (Lift I) I where
  project := Prod.fst
  lift i := (i,0)
  section_eq _ := rfl

/-- Ordinary invariance under a common shift by a whole period. -/
def Invariant (A : Lift I → Lift I → ℝ) :=
  ∀ (i : I) (x : Sheet) (j : I) (y z : Sheet), A (i,x+z) (j,y+z) = A (i,x) (j,y)

theorem Invariant.joint {A : Lift I → Lift I → ℝ} (h : Invariant A) :
    (quotient I).Joint A := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  change i = j at e
  subst j
  refine ⟨Equiv.prodCongr (Equiv.refl I) (Equiv.addRight (y-x)),?_⟩
  rintro ⟨k,z⟩
  refine ⟨rfl,?_⟩
  change A (i,y) (k,z+(y-x)) = _
  simpa only [show x+(y-x) = y by abel] using h i x k z (y-x)

def line : Grid ℤ where
  dist x y := (x-y).natAbs
  self x := by simp
  sym x y := by omega
  triangle x y z := by omega

def lattice := line.box (line.box line)

def coordinate (x : ZMod n) (u : ℤ) := x.valMinAbs + n*u

def point (p : I → Grid.Sites n m l) (x : Lift I) : Sheet :=
  (coordinate (p x.1).1 x.2.1,coordinate (p x.1).2.1 x.2.2.1,coordinate (p x.1).2.2 x.2.2.2)

def grid (p : I → Grid.Sites n m l) := lattice.pull (point p)

def shortest (n m l : ℕ) := min n (min m l)

theorem reduction (x : ZMod n) (u : ℤ) : (coordinate x u : ZMod n) = x := by
  rw [coordinate,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
    zero_mul,add_zero,ZMod.coe_valMinAbs]

theorem line_distance (x : ZMod n) {u v : ℤ} (h : u ≠ v) :
    n ≤ line.dist (coordinate x u) (coordinate x v) := by
  change n ≤ (coordinate x u - coordinate x v).natAbs
  rw [show coordinate x u - coordinate x v = (n:ℤ) * (u-v) by unfold coordinate; ring,
    Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem separated (p : I → Grid.Sites n m l) :
    (quotient I).Separated (grid p) (shortest n m l) := by
  rintro ⟨i,x,y,z⟩ ⟨j,u,v,w⟩ e ne
  change j = i at e
  subst j
  rw [Grid.d,Nat.cast_le]
  change min n (min m l) ≤ max
    (line.dist (coordinate (p i).1 x) (coordinate (p i).1 u))
    (max (line.dist (coordinate (p i).2.1 y) (coordinate (p i).2.1 v))
      (line.dist (coordinate (p i).2.2 z) (coordinate (p i).2.2 w)))
  by_cases a : x = u
  · by_cases b : y = v
    · have c : z ≠ w := by rintro rfl; exact ne (by rw [a,b])
      exact le_trans ((min_le_right _ _).trans (min_le_right _ _))
        (le_max_of_le_right (le_max_of_le_right (line_distance _ c)))
    exact le_trans ((min_le_right _ _).trans (min_le_left _ _))
      (le_max_of_le_right (le_max_of_le_left (line_distance _ b)))
  exact le_trans (min_le_left _ _) (le_max_of_le_left (line_distance _ a))

end Sheets

end KSVacuum.Hessian.Cover
