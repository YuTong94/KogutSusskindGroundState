import KSVacuum.RegularUpperChessPanes
import KSVacuum.RegularUpperChessMean
import KSVacuum.CoverKernelReflectChess

/-!
# One-axis chessboard estimates for physical arrays
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

variable {I J H : Type} {m : ℕ}

variable [Fintype I] [Fintype J] [Fintype H]
  (x : I → ZMod N) (y : J → ZMod M) (t : H → ZMod T)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero m]
  {d s : ℝ} (p : 0 < d) (q : 0 < s) (h : 36*(d*s) ≤ 1)
include p q h

theorem equalX (D : Cut N (2*m) (fun _ => a)) {F : Marks (ZMod (2*m)) J H a b c}
    (e : Good F) :
    mass D.point y t (kernelLimit d s spatialPotential) F ≤
      Chess.mean (fun i => mass D.point y t (kernelLimit d s spatialPotential)
        (repeatX (F i))) := by
  have r := D.east_equal p q h (fun i => rowX y t (F i))
    (fun i => rowX_bounded y t (e i))
  simpa only [mass,Chess.mean,ZMod.card,rowX_alt,arrayX] using r

theorem equalY (D : Cut M (2*m) (fun _ => b)) {F : Marks I (ZMod (2*m)) H a b c}
    (e : Good F) :
    mass x D.point t (kernelLimit d s spatialPotential) F ≤
      Chess.mean (fun j => mass x D.point t (kernelLimit d s spatialPotential)
        (repeatY fun i => F i j)) := by
  have r := D.north_equal p q h (fun j => rowY x t (fun i => F i j))
    (fun j => rowY_bounded x t (fun i => e i j))
  simpa only [mass,Chess.mean,ZMod.card,rowY_alt,arrayY] using r

theorem equalT (D : Cut T (2*m) (fun _ => c)) {F : Marks I J (ZMod (2*m)) a b c}
    (e : Good F) :
    mass x y D.point (kernelLimit d s spatialPotential) F ≤
      Chess.mean (fun k => mass x y D.point (kernelLimit d s spatialPotential)
        (repeatT fun i j => F i j k)) := by
  have r := D.equal (sampled_plane p q h) (fun k => rowT x y (fun i j => F i j k))
    (fun k => rowT_bounded x y (fun i j => e i j k))
  simpa only [mass,Chess.mean,ZMod.card,rowT_alt,arrayT] using r

end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
