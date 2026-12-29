import KSVacuum.RegularUpperChessLayers
import KSVacuum.RegularUpperChessPanes
import KSVacuum.CoverKernelReflectSlot

/-!
# Applying disjoint-strip tests to translated and reflected tiles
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

variable (r : I → Bool) (s : J → Bool) (u : H → Bool) (f : Tile a b c → ℝ)

theorem slotX :
    slot x r (rowX y t (acrossX s u f)) ∘ eastView = array x y t (oriented r s u f) := by
  funext U
  rw [Function.comp_apply,slot,array]
  refine prod_congr rfl fun i _ => ?_
  rw [rowX]
  refine prod_congr rfl fun j _ => prod_congr rfl fun k _ => ?_
  rw [orientedX]
  cases r i <;> rfl

theorem slotY :
    slot y s (rowY x t (acrossY r u f)) ∘ northView = array x y t (oriented r s u f) := by
  funext U
  rw [array,Finset.prod_comm,Function.comp_apply,slot]
  refine prod_congr rfl fun j _ => ?_
  rw [rowY]
  refine prod_congr rfl fun i _ => prod_congr rfl fun k _ => ?_
  rw [orientedY]
  cases s j <;> rfl

theorem slotT :
    slot t u (rowT x y (acrossT r s f)) = array x y t (oriented r s u f) := by
  funext U
  rw [array,Finset.prod_comm_cycle,slot]
  refine prod_congr rfl fun k _ => ?_
  rw [rowT]
  unfold oriented
  cases u k <;> rfl

variable {R : ℕ} [NeZero m]

theorem nextX (D : Cut R (2*m) (fun _ => a)) :
    D.test (alternate (rowX y t (acrossX s u f))) ∘ eastView =
      array D.point y t (oriented sign s u f) := by
  rw [rowX_alt,arrayX,repeatX_across]

theorem nextY (D : Cut R (2*m) (fun _ => b)) :
    D.test (alternate (rowY x t (acrossY r u f))) ∘ northView =
      array x D.point t (oriented r sign u f) := by
  rw [rowY_alt,arrayY,repeatY_across]

theorem nextT (D : Cut R (2*m) (fun _ => c)) :
    D.test (alternate (rowT x y (acrossT r s f))) =
      array x y D.point (oriented r s sign f) := by
  rw [rowT_alt,arrayT,repeatT_across]

end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
