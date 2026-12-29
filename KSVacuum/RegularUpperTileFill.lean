import KSVacuum.RegularUpperTileInterior
import KSVacuum.RegularUpperChessOrientation

/-!
# Filling integer coordinates and reading a finite closed tile
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

def index (w : ℕ) (x : ℤ) : Fin (w+1) :=
  ⟨x.toNat % (w+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem index_value {x : ℤ} (p : 0 ≤ x) (q : x ≤ a) :
    ((index a x).val:ℤ) = x := by
  change ((x.toNat % (a+1):ℕ):ℤ) = x
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < a+1)]
  omega

def fill (V : Tile a b c) (e : Edge 0 0 0) :=
  ![V.1 (index a (coord e.1 0)) (index (b+1) (coord e.1 1)) (index (c+1) (coord e.1 2)),
    V.2.1 (index (a+1) (coord e.1 0)) (index b (coord e.1 1)) (index (c+1) (coord e.1 2)),
    V.2.2 (index (a+1) (coord e.1 0)) (index (b+1) (coord e.1 1)) (index c (coord e.1 2))]
      e.2

theorem fill_measurable : Measurable (@fill a b c) := by
  apply Measurable.of_eval
  rintro ⟨v,i⟩
  fin_cases i <;> simp [fill] <;> fun_prop

def turn (r : Bool) (i : Fin a) := if r then i.rev else i

theorem turn_value (r : Bool) {x : ℤ} (p : 0 ≤ x) (q : x ≤ a) :
    ((turn r (index a x)).val:ℤ) = if r then (a:ℤ)-x else x := by
  have e := index_value p q
  cases r
  · exact e
  change ((index a x).rev.val:ℤ) = (a:ℤ)-x
  rw [Fin.val_rev]
  omega

def orient (r s u : Bool) (V : Tile a b c) := orientX r (orientY s (orientT u V))

def inverseIf (r : Bool) (z : GroupQ) := if r then z⁻¹ else z

variable (r s u : Bool) (V : Tile a b c)
theorem orient_east (i j k) : (orient r s u V).1 i j k =
    inverseIf r (V.1 (turn r i) (turn s j) (turn u k)) := by
  cases r <;> cases s <;> cases u <;> rfl

theorem orient_north (i j k) : (orient r s u V).2.1 i j k =
    inverseIf s (V.2.1 (turn r i) (turn s j) (turn u k)) := by
  cases r <;> cases s <;> cases u <;> rfl

theorem orient_time (i j k) : (orient r s u V).2.2 i j k =
    inverseIf u (V.2.2 (turn r i) (turn s j) (turn u k)) := by
  cases r <;> cases s <;> cases u <;> rfl

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
