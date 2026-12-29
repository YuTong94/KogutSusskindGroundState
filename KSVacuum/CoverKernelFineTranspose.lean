import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Transposing the two finite coordinate products of a path measure
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory
variable (I J : Type) [Fintype I] [Fintype J] {X : Type} [MeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem uncurry_law :
    MeasurePreserving (MeasurableEquiv.curry I J X).symm
      (Measure.pi fun _ : I => Measure.pi fun _ : J => μ)
      (Measure.pi fun _ : I × J => μ) := by
  refine ⟨(MeasurableEquiv.curry I J X).symm.measurable,?_⟩
  refine (Measure.pi_eq (fun s _ => ?_)).symm
  have e : (MeasurableEquiv.curry I J X).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (fun j => s (i,j))) := by
    ext f
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left]
    exact ⟨fun h i j => h (i,j),fun h p => h p.1 p.2⟩
  rw [MeasurableEquiv.map_apply,e,Measure.pi_pi,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun _ _ => Measure.pi_pi ..

theorem curry_law :
    MeasurePreserving (MeasurableEquiv.curry I J X)
      (Measure.pi fun _ : I × J => μ)
      (Measure.pi fun _ : I => Measure.pi fun _ : J => μ) :=
  (uncurry_law I J μ).symm (MeasurableEquiv.curry I J X).symm

def transpose (I J X : Type) [MeasurableSpace X] : (I → J → X) ≃ᵐ (J → I → X) where
  toFun f j i := f i j
  invFun f i j := f j i
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun f : I → J → X => fun j i => f i j)
    fun_prop
  measurable_invFun := by
    change Measurable (fun f : J → I → X => fun i j => f j i)
    fun_prop

theorem transpose_law :
    MeasurePreserving (transpose I J X)
      (Measure.pi fun _ : I => Measure.pi fun _ : J => μ)
      (Measure.pi fun _ : J => Measure.pi fun _ : I => μ) := by
  have e := (measurePreserving_piCongrLeft (fun _ : I × J => μ) (Equiv.prodComm J I)).symm
    (MeasurableEquiv.piCongrLeft (fun _ => X) (Equiv.prodComm J I))
  exact (curry_law J I μ).comp (e.comp (uncurry_law I J μ))

end KSVacuum.Haar.Forest.Rect.Slices
