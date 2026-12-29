import KSVacuum.RegularUpperChessTile
import KSVacuum.CoverKernelReflectRotation
import KSVacuum.CoverKernelReflectPanes

/-!
# Restriction of each oriented strip to a closed tile
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

def fromX (y : ZMod M) (t : ZMod T) (z : Strip M T a) : Tile a b c :=
  (fun i j k => z.2 i (y+↑j.val,t+↑k.val),
   fun i j k => z.1 i ((y+↑j.val,t+↑k.val),.x),
   fun i j k => z.1 i ((y+↑j.val,t+↑k.val),.y))

def fromY (x : ZMod N) (t : ZMod T) (z : Strip T N b) : Tile a b c :=
  (fun i j k => z.1 j ((t+↑k.val,x+↑i.val),.y),
   fun i j k => z.2 j (t+↑k.val,x+↑i.val),
   fun i j k => z.1 j ((t+↑k.val,x+↑i.val),.x))

def fromT (x : ZMod N) (y : ZMod M) (z : Strip N M c) : Tile a b c :=
  (fun i j k => z.1 k ((x+↑i.val,y+↑j.val),.x),
   fun i j k => z.1 k ((x+↑i.val,y+↑j.val),.y),
   fun i j k => z.2 k (x+↑i.val,y+↑j.val))

variable (x : ZMod N) (y : ZMod M) (t : ZMod T)

theorem fromX_measurable : Measurable (fromX (a := a) (b := b) (c := c) y t) := by
  unfold fromX
  fun_prop

theorem fromY_measurable : Measurable (fromY (a := a) (b := b) (c := c) x t) := by
  unfold fromY
  fun_prop

theorem fromT_measurable : Measurable (fromT (a := a) (b := b) (c := c) x y) := by
  unfold fromT
  fun_prop

theorem fromX_reverse (z : Strip M T a) :
    fromX y t (reverseStrip z) = flipX (fromX (b := b) (c := c) y t z) := rfl

theorem fromY_reverse (z : Strip T N b) :
    fromY x t (reverseStrip z) = flipY (fromY (a := a) (c := c) x t z) := rfl

theorem fromT_reverse (z : Strip N M c) :
    fromT x y (reverseStrip z) = flipT (fromT (a := a) (b := b) x y z) := rfl

variable (U : Edge N M T → GroupQ) {J : ℕ} {W : ZMod J → ℕ}

theorem fromX_pane (D : Cut N J W) (i : ZMod J) :
    fromX y t (D.localStrip i (relabel (rollEdges N M T) U)) =
      read (a := W i) (b := b) (c := c) (D.point i) y t U := rfl

theorem fromY_pane (D : Cut M J W) (j : ZMod J) :
    fromY x t (D.localStrip j (relabel (rollEdges M T N) (relabel (rollEdges N M T) U))) =
      read (a := a) (b := W j) (c := c) x (D.point j) t U := rfl

theorem fromT_pane (D : Cut T J W) (k : ZMod J) :
    fromT x y (D.localStrip k U) =
      read (a := a) (b := b) (c := W k) x y (D.point k) U := rfl

end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
