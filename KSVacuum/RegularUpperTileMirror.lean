import KSVacuum.RegularUpperTileCore
import KSVacuum.RegularUpperTileReversal

/-!
# Reflection permutes the plaquettes with two layers of clearance
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

def mirrorCoord (r : Bool) (z d : ℤ) : ℤ := if r then 8 - d - z else z

def mirror (f : Fin 3 → Bool) (i j : Fin 3) (v : Place) : Place :=
  (mirrorCoord (f 0) (coord v 0) (rise i j 0),
   mirrorCoord (f 1) (coord v 1) (rise i j 1),
   mirrorCoord (f 2) (coord v 2) (rise i j 2))

variable (f : Fin 3 → Bool) (v : Place) (i j q : Fin 3)

theorem coord_mirror :
    coord (mirror f i j v) q = mirrorCoord (f q) (coord v q) (rise i j q) := by
  fin_cases q <;> rfl

theorem mirror_twice : mirror f i j (mirror f i j v) = v := by
  have d (k : Fin 3) : coord (mirror f i j (mirror f i j v)) k = coord v k := by
    rw [coord_mirror,coord_mirror,mirrorCoord,mirrorCoord]
    split_ifs <;> omega
  exact Prod.ext (d 0) (Prod.ext (d 1) (d 2))

theorem Core.mirror {v : Place} {i j : Fin 3} (e : Core v i j) :
    Core (Local.mirror f i j v) i j := by
  intro k
  have d := e k
  rw [coord_mirror,mirrorCoord]
  split_ifs <;> omega

theorem coord_advance :
    coord (advance v i (f i)) q =
      coord v q + if f q then (if i = q then 1 else 0) else 0 := by
  by_cases h : i = q
  · subst q
    cases f i <;> simp [advance,coord_step]
  cases f i <;> simp [advance,coord_step,h]

theorem coord_source (R : View N M T) :
    coord (R.source i j v) q = coord v q + if R.facing q then rise i j q else 0 := by
  rw [View.source,coord_advance,coord_advance,rise]
  cases R.facing q <;> simp [add_assoc]

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
