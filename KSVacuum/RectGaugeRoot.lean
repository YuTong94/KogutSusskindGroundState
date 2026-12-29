import KSVacuum.RectGaugeTriple
import KSVacuum.RectHessianInterpolation

/-!
# Transport of the parent frame to the actual forest roots
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)

def rootFrame (x : Vert N M T) := H (P.parentCell (P.forest.root x))

theorem rootFrame_anchor : P.rootFrame H (P.anchor v) = H v := by
  have t : P.forest.d (P.anchor v) = 0 := (P.height_zero _).mpr (P.at_anchor v)
  rw [rootFrame,P.forest.root_of_zero _ t,P.cell_anchor]

theorem rootFrame_root : P.rootFrame H (P.forest.root x) = P.rootFrame H x := by
  rw [rootFrame,P.forest.root_of_zero _ (P.forest.root_zero _)]
  rfl

theorem reference_frame :
    P.reference (changeFrame V H) = changeFrame (P.reference V) (H ∘ P.parentCell) := by
  funext z
  rcases z with ⟨x,i⟩
  by_cases h : P.Crosses x i
  · simp only [reference,changeFrame,h,ite_true,Function.comp_apply,tip,(P.leave x i h).1]
  simp [reference,changeFrame,h,tip,(P.stay x i h).1]

theorem fixed_frame (e : Edge N M T) :
    P.routing.fixed (P.reference (changeFrame V H)) e =
      (P.rootFrame H e.1)⁻¹ * P.routing.fixed (P.reference V) e * P.rootFrame H (tip e) := by
  rw [P.reference_frame]
  exact P.routing.fixed_act (P.reference V) (H ∘ P.parentCell) e

theorem child_fixed_frame (e : Edge N M T) :
    P.routing.fixed (changeFrame U (P.rootFrame H)) e =
      (P.rootFrame H e.1)⁻¹ * P.routing.fixed U e * P.rootFrame H (tip e) := by
  change P.routing.fixed (P.routing.act U (P.rootFrame H)) e = _
  rw [P.routing.fixed_act,P.rootFrame_root,P.rootFrame_root]
  rfl

theorem child_block_frame :
    P.block (changeFrame U (P.rootFrame H)) = changeFrame (P.block U) H := by
  rw [P.block_gauge,show P.rootFrame H ∘ P.anchor = H from funext (fun v => P.rootFrame_anchor v H)]

end KSVacuum.Haar.Forest.Rect.Mesh
