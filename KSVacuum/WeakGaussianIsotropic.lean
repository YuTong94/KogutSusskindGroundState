import KSVacuum.VarianceSymmetryLinear
import KSVacuum.RectBlockExponential

/-!
# A linear color response commuting with simultaneous frame changes is scalar
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


def cycleFrame : GroupQ :=
  ⟨⟨1/2,1/2,1/2,1/2⟩,by constructor <;> ext <;> norm_num⟩

theorem halfTurn (x : Color) :
    Mesh.turn (axisFrame 0) x = ![x 0,-x 1,-x 2] := by
  apply embed_injective
  rw [turn_embed,axis_rotation]
  ext <;> simp [embed_apply,Fin.sum_univ_three,gen,axisQ]

theorem thirdTurn (x : Color) :
    Mesh.turn cycleFrame x = ![x 2,x 0,x 1] := by
  apply embed_injective
  rw [turn_embed,adj]
  have a : (cycleFrame : ℍ)⁻¹ = star (cycleFrame : ℍ) := by
    apply mul_left_cancel₀ (unit_ne cycleFrame)
    rw [mul_inv_cancel₀ (unit_ne _)]
    exact cycleFrame.property.2.symm
  rw [a]
  ext <;> simp [embed_apply,Fin.sum_univ_three,gen,axisQ,cycleFrame] <;> ring

def red : Color := ![1,0,0]
def green : Color := ![0,1,0]
def blue : Color := ![0,0,1]

theorem isotropic (L : Color →ₗ[ℝ] Color)
    (h : ∀ g x, L (Mesh.turn g x) = Mesh.turn g (L x)) (x : Color) :
    L x = L red 0 • x := by
  have a := h (axisFrame 0) red
  rw [halfTurn,halfTurn,show ![red 0,-red 1,-red 2] = red by simp [red]] at a
  have e : L red = L red 0 • red := by
    have b := congrFun a 1
    have c := congrFun a 2
    simp only [Matrix.cons_val_one,Matrix.cons_val_two] at b c
    funext i
    fin_cases i <;> simp [red] at * <;> linarith
  have g : L green = L red 0 • green := by
    have s : Mesh.turn cycleFrame red = green := by rw [thirdTurn]; rfl
    rw [← s,h]
    exact (congrArg (Mesh.turn cycleFrame) e).trans (map_smul _ _ _)
  have b : L blue = L red 0 • blue := by
    have s : Mesh.turn cycleFrame green = blue := by rw [thirdTurn]; rfl
    rw [← s,h,g,map_smul]
  have r : x = x 0 • red + x 1 • green + x 2 • blue := by
    funext i
    fin_cases i <;> simp [red,green,blue]
  calc
    _ = x 0 • L red + x 1 • L green + x 2 • L blue := by
      exact (congrArg L r).trans (by rw [map_add,map_add,map_smul,map_smul,map_smul])
    _ = _ := by
      rw [g,b]
      conv_lhs => lhs; lhs; rhs; rw [e]
      rw [smul_comm (x 0),smul_comm (x 1),smul_comm (x 2),← smul_add,← smul_add,← r]

end Cells

end KSVacuum.Weak.Gaussian
