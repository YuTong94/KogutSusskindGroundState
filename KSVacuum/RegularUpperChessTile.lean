import KSVacuum.CoverKernelReflectStrip

/-!
# Link coordinates of a closed rectangular tile
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice

/-- A tile of widths a+1, b+1, c+1. In each direction the starting
point of a link may lie on either transverse boundary. -/
abbrev Tile (a b c : ℕ) :=
  (Fin (a+1) → Fin (b+2) → Fin (c+2) → GroupQ) ×
  (Fin (a+2) → Fin (b+1) → Fin (c+2) → GroupQ) ×
  (Fin (a+2) → Fin (b+2) → Fin (c+1) → GroupQ)

namespace Tile

variable {a b c N M T : ℕ}

def read (x : ZMod N) (y : ZMod M) (t : ZMod T) (U : Edge N M T → GroupQ) :
    Tile a b c :=
  (fun i j k => U ((x+↑i.val,y+↑j.val,t+↑k.val),0),
   fun i j k => U ((x+↑i.val,y+↑j.val,t+↑k.val),1),
   fun i j k => U ((x+↑i.val,y+↑j.val,t+↑k.val),2))

def flipX (A : Tile a b c) : Tile a b c :=
  (fun i j k => (A.1 i.rev j k)⁻¹,
   fun i j k => A.2.1 i.rev j k,
   fun i j k => A.2.2 i.rev j k)

def flipY (A : Tile a b c) : Tile a b c :=
  (fun i j k => A.1 i j.rev k,
   fun i j k => (A.2.1 i j.rev k)⁻¹,
   fun i j k => A.2.2 i j.rev k)

def flipT (A : Tile a b c) : Tile a b c :=
  (fun i j k => A.1 i j k.rev,
   fun i j k => A.2.1 i j k.rev,
   fun i j k => (A.2.2 i j k.rev)⁻¹)

theorem read_measurable (x : ZMod N) (y : ZMod M) (t : ZMod T) :
    Measurable (read (a := a) (b := b) (c := c) x y t) := by
  unfold read
  fun_prop

theorem flipX_measurable : Measurable (@flipX a b c) := by
  unfold flipX
  fun_prop

theorem flipY_measurable : Measurable (@flipY a b c) := by
  unfold flipY
  fun_prop

theorem flipT_measurable : Measurable (@flipT a b c) := by
  unfold flipT
  fun_prop

end Tile
end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
