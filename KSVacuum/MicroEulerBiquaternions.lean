import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import KSVacuum.MicroEulerBounds

/-!
# A complex Banach algebra for the analytic continuation of quaternion paths
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion

abbrev Biquat := ℍ[ℂ]

def coords : Biquat ≃ₗ[ℂ] Fin 4 → ℂ :=
  QuaternionAlgebra.linearEquivTuple (-1 : ℂ) (0 : ℂ) (-1 : ℂ)

def act (q : Biquat) : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => coords (q * coords.symm x)
      map_add' := fun x y => by rw [map_add,mul_add,map_add]
      map_smul' := fun c x => by rw [map_smul,mul_smul_comm,map_smul]; rfl }

theorem act_apply (q : Biquat) (x : Fin 4 → ℂ) :
    act q x = coords (q * coords.symm x) := rfl

def regular : Biquat →ₐ[ℂ] ((Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) where
  toFun := act
  map_zero' := by ext x; simp [act_apply]
  map_one' := by ext x; simp [act_apply]
  map_add' := by intros; ext x; simp [act_apply,add_mul]
  map_mul' := by intros; ext x; simp [act_apply,mul_assoc]
  commutes' := by
    intro c
    ext x
    simp [act_apply,Algebra.algebraMap_eq_smul_one]

theorem regular_injective : Function.Injective regular := by
  intro p q h
  have b : act p (coords 1) = act q (coords 1) := congrArg (fun L => L (coords 1)) h
  simpa [act_apply] using b

scoped instance biRing : NormedRing Biquat :=
  NormedRing.induced _ _ regular regular_injective

scoped instance biAlgebra : NormedAlgebra ℂ Biquat where
  norm_smul_le c x := by
    change ‖regular (c • x)‖ ≤ ‖c‖ * ‖regular x‖
    rw [map_smul,norm_smul]

scoped instance biReal : NormedSpace ℝ Biquat := NormedSpace.restrictScalars ℝ ℂ _

scoped instance biComplete : CompleteSpace Biquat :=
  FiniteDimensional.completeSpace ℂ Biquat

end KSVacuum.Physical.MicroEuler
