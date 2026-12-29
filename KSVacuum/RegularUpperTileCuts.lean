import KSVacuum.RegularUpperTileInterior

/-!
# An integer knot word from a retained tile into its supporting tile
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

/-- From a tile with a+1 intervals to one with A+1 intervals. Only
the values between the two endpoints enter the local operator. -/
structure Cuts (k A a : ℕ) where
  t : ℤ → ℤ
  zero : t 0 = 0
  end_eq : t ((a:ℤ)+1) = (A:ℤ)+1
  span : ∀ i, (k:ℤ) ≤ t (i+1) - t i ∧ t (i+1) - t i ≤ (k:ℤ)+1

namespace Cuts
variable (P : Cuts k A a)

def straight (u : A+1 = (a+1)*k) : Cuts k A a where
  t i := i*k
  zero := zero_mul _
  end_eq := by exact_mod_cast u.symm
  span i := by rw [add_mul,one_mul,add_sub_cancel_left]; omega

theorem mono : Monotone P.t := by
  apply monotone_int_of_le_succ
  intro i
  have := (P.span i).1
  omega

theorem interior {i : ℤ} (u : 1 ≤ i) (v : i ≤ a) :
    (k:ℤ) ≤ P.t i ∧ P.t i + k ≤ (A:ℤ)+1 := by
  have r := P.mono u
  have s := P.mono v
  have p := (P.span 0).1
  have q := (P.span a).1
  rw [P.zero,zero_add] at p
  rw [P.end_eq] at q
  omega

theorem collar {i d : ℤ} (u : 1 ≤ i ∧ i ≤ a) (h : d.natAbs < k) :
    1 ≤ P.t i + d ∧ P.t i + d ≤ A := by
  have := P.interior u.1 u.2
  omega

end Cuts

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
