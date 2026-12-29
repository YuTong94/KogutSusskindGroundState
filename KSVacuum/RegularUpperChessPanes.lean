import KSVacuum.RegularUpperChessRows
import KSVacuum.CoverKernelReflectViews

/-!
# Grouping closed-tile arrays into strips in all three directions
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

variable {L : ℕ} [NeZero L]

theorem arrayX (D : Cut N L (fun _ => a)) (F : Marks (ZMod L) J H a b c) :
    D.test (fun i => rowX y t (F i)) ∘ eastView = array D.point y t F := rfl

theorem arrayY (D : Cut M L (fun _ => b)) (F : Marks I (ZMod L) H a b c) :
    D.test (fun j => rowY x t (fun i => F i j)) ∘ northView = array x D.point t F := by
  funext U
  unfold array
  rw [Finset.prod_comm]
  rfl

theorem arrayT (D : Cut T L (fun _ => c)) (F : Marks I J (ZMod L) a b c) :
    D.test (fun k => rowT x y (fun i j => F i j k)) = array x y D.point F := by
  funext U
  unfold array
  rw [Finset.prod_comm_cycle]
  rfl

end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
