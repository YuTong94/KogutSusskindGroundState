import KSVacuum.RegularUpperTileFill
import KSVacuum.CoverKernelReflectInside

/-!
# Reading a closed subbox commutes with all three reflections
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {r s u d : ℕ}

def injectIndex (h : r+a ≤ A) (i : Fin (a+d)) : Fin (A+d) :=
  ⟨r+i.val,by omega⟩

theorem turn_index (h : r+a ≤ A) (f : Bool) (i : Fin (a+d)) :
    turn f (injectIndex h i) = injectIndex (inner_bound a r h f) (turn f i) := by
  cases f
  · rfl
  apply Fin.ext
  change (injectIndex h i).rev.val = innerOffset A a r true + i.rev.val
  rw [Fin.val_rev,Fin.val_rev]
  simp only [injectIndex,innerOffset,↓reduceIte]
  omega

variable (p : r+a ≤ A) (q : s+b ≤ B) (t : u+c ≤ C)

def piece (V : Tile A B C) : Tile a b c :=
  (fun i j k => V.1 (injectIndex p i) (injectIndex q j) (injectIndex t k),
   fun i j k => V.2.1 (injectIndex p i) (injectIndex q j) (injectIndex t k),
   fun i j k => V.2.2 (injectIndex p i) (injectIndex q j) (injectIndex t k))

theorem piece_measurable : Measurable (piece p q t) := by
  unfold piece
  fun_prop

theorem piece_read (x : ZMod N) (y : ZMod M) (z : ZMod T) (U : Edge N M T → GroupQ) :
    piece p q t (read x y z U) = read (N := N) (M := M) (T := T) (x+↑r) (y+↑s) (z+↑u) U := by
  simp only [piece,read,injectIndex,Nat.cast_add,add_assoc]

theorem piece_orient (x y z : Bool) (V : Tile A B C) :
    piece p q t (orient x y z V) =
      orient x y z (piece (inner_bound a r p x) (inner_bound b s q y)
        (inner_bound c u t z) V) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i j k
  · simp only [piece,orient_east,turn_index]
  · simp only [piece,orient_north,turn_index]
  simp only [piece,orient_time,turn_index]

theorem piece_mark (x y z : Bool) (i : ZMod N) (j : ZMod M) (k : ZMod T)
    (U : Edge N M T → GroupQ) :
    piece p q t (orient x y z (read i j k U)) =
      orient x y z (read (N := N) (M := M) (T := T) (i+↑(innerOffset A a r x)) (j+↑(innerOffset B b s y))
        (k+↑(innerOffset C c u z)) U) := by
  rw [piece_orient,piece_read]

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
