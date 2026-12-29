import KSVacuum.RegularUpperTileCuts

/-!
# The image of each interior edge has room for every sampled offset
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

theorem eq_of_coord {v w : Place} (h : ∀ i, coord v i = coord w i) : v = w :=
  Prod.ext (h 0) (Prod.ext (h 1) (h 2))

structure Zoom (k A B C a b c : ℕ) where
  east : Cuts k A a
  north : Cuts k B b
  time : Cuts k C c

namespace Zoom
variable (P : Zoom k A B C a b c)

def anchor (v : Place) : Place := (P.east.t v.1,P.north.t v.2.1,P.time.t v.2.2)

def width (v : Place) (i : Fin 3) :=
  coord (P.anchor (v+step i)) i - coord (P.anchor v) i

theorem tip (v : Place) (i : Fin 3) :
    shiftAt (P.anchor v) i (P.width v i) = P.anchor (v+step i) := by
  apply eq_of_coord
  intro j
  rw [coord_shift,width]
  by_cases z : i = j
  · subst j
    rw [ite_eq_left rfl]
    omega
  rw [ite_eq_right z,add_zero]
  fin_cases i <;> fin_cases j <;> simp_all [coord,anchor,step]

theorem space {v : Place} (h : Inside a b c v) (p : 0 < k)
    {x y : ℤ} (u : x.natAbs < k) (w : y.natAbs < k) :
    Inside A B C (P.anchor v) ∧ Inside A B C (shiftAt (P.anchor v) 0 x) ∧
      Inside A B C (offsetAt (P.anchor v) x y) := by
  obtain ⟨r,s,t⟩ := (inside_iff v).mp h
  have z : (0:ℤ).natAbs < k := p
  have i := P.east.collar r z
  have j := P.north.collar s z
  have l := P.time.collar t z
  rw [add_zero] at i j l
  have i' := P.east.collar r u
  have j' := P.north.collar s w
  rw [offsetAt,move_x,move_y,inside_iff,inside_iff,inside_iff]
  exact ⟨⟨i,j,l⟩,⟨i',j,l⟩,⟨i',j',l⟩⟩

end Zoom

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
