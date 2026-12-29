import KSVacuum.RegularUpperChessTile

/-!
# Interior links on integer coordinates in a rectangular tile
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

abbrev Place := Vert 0 0 0
abbrev Field := Edge 0 0 0 → GroupQ

def decode (z : ZMod 0) : ℤ := z

theorem decode_move (z : ZMod 0) (d : ℤ) : decode (z + @Int.cast (ZMod 0) _ d) = decode z + d := rfl

def coord (v : Place) (i : Fin 3) : ℤ := ![decode v.1,decode v.2.1,decode v.2.2] i
def extent (a b c : ℕ) (i : Fin 3) : ℤ := ![(a:ℤ),b,c] i

/-- One retained interval of clearance remains after every averaging step. -/
def Inside (a b c : ℕ) (v : Place) :=
  ∀ i, 1 ≤ coord v i ∧ coord v i ≤ extent a b c i

def Same (a b c : ℕ) (U V : Field) :=
  ∀ v i, Inside a b c v → Inside a b c (v + step i) → U (v,i) = V (v,i)

theorem coord_shift (v : Place) (i j : Fin 3) (d : ℤ) :
    coord (shiftAt v i d) j = coord v j + if i = j then d else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coord,move_x,move_y,move_t,decode_move]

theorem coord_step (v : Place) (i j : Fin 3) :
    coord (v+step i) j = coord v j + if i = j then 1 else 0 := by
  rw [← shift_one,coord_shift]

theorem inside_iff (v : Place) :
    Inside a b c v ↔
    (1 ≤ decode v.1 ∧ decode v.1 ≤ a) ∧ (1 ≤ decode v.2.1 ∧ decode v.2.1 ≤ b) ∧
      (1 ≤ decode v.2.2 ∧ decode v.2.2 ≤ c) := by
  refine ⟨fun h => ⟨h 0,h 1,h 2⟩,fun h i => ?_⟩
  fin_cases i
  · exact h.1
  · exact h.2.1
  exact h.2.2

theorem Inside.between {v : Place} {i : Fin 3} {x y : ℤ} (p : Inside a b c v)
    (q : Inside a b c (shiftAt v i y)) (u : 0 ≤ x) (w : x ≤ y) :
    Inside a b c (shiftAt v i x) := by
  intro j
  have d := p j
  have e := q j
  rw [coord_shift] at e ⊢
  split <;> split at e <;> omega

variable {U V W : Field}

theorem Same.refl (U : Field) : Same a b c U U := fun _ _ _ _ => rfl

theorem Same.trans (u : Same a b c U V) (v : Same a b c V W) : Same a b c U W :=
  fun x i p q => (u x i p q).trans (v x i p q)

theorem Same.symm (u : Same a b c U V) : Same a b c V U :=
  fun x i p q => (u x i p q).symm

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
