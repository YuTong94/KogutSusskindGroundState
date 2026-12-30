import KSVacuum.WeakGaussianRotate
import KSVacuum.WeakMaxwellOrbit
import KSVacuum.RectGaugeTriple
import KSVacuum.ColoredOperator

/-!
# Orthogonal colour rotations from the actual closing quaternion
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


open Matrix CircleLog TreeChart.Twisted

theorem adj_turn (g : GroupQ) (x : ℍ) : adj g x = Oscillator.Colour.turn g x := by
  have b : star (reprQ g) = (g.val)⁻¹ := by
    apply mul_left_cancel₀ (unit_ne g)
    rw [mul_inv_cancel₀ (unit_ne g)]
    exact g.property.2
  change g.val * x * (g.val)⁻¹ = reprQ g * x * star (reprQ g)
  rw [b]
  rfl

def rotation (g : GroupQ) : Rotation (Fin 3) :=
  ⟨LinearMap.toMatrix' (Mesh.turn g).toLinearMap,mem_unitaryGroup_iff'.mpr (by
    ext i j
    simp only [Matrix.mul_apply,Matrix.star_apply,LinearMap.toMatrix'_apply,
      ContinuousLinearMap.coe_coe,star_trivial]
    rw [turn_dot]
    simp [Pi.single_apply,Matrix.one_apply,eq_comm])⟩

theorem rotation_apply (g : GroupQ) (x : Color) : (rotation g).val *ᵥ x = Mesh.turn g x :=
  LinearMap.toMatrix'_mulVec _ _

theorem rotation_embed (g : GroupQ) (x : Color) :
    embed ((rotation g).val *ᵥ x) = Oscillator.Colour.turn g (embed x) := by
  rw [rotation_apply,turn_embed,adj_turn]

def rotationHom : GroupQ →* Rotation (Fin 3) where
  toFun := rotation
  map_one' := by
    apply Subtype.ext
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    change (rotation 1).val *ᵥ v = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v
    apply embed_injective
    rw [rotation_embed,one_mulVec,turn_one]
  map_mul' g h := by
    apply Subtype.ext
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    change (rotation (g*h)).val *ᵥ v = ((rotation g).val * (rotation h).val) *ᵥ v
    apply embed_injective
    rw [← mulVec_mulVec,rotation_embed,rotation_embed,rotation_embed,turn_comp]

theorem rotation_power (g : GroupQ) (x : Color) (n : ℤ) :
    (rotation g ^ n).val *ᵥ x = Mesh.turn (g^n) x := by
  rw [← rotation_apply]
  exact congrArg (fun A : Rotation (Fin 3) => A.val *ᵥ x) (map_zpow rotationHom g n).symm

end Cells

end KSVacuum.Weak.Gaussian
