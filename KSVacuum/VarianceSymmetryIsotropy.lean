import KSVacuum.VarianceSymmetryTaylor

/-!
# The normalized parent Taylor array inherits isotropy at every degree
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {I : Type}

theorem simultaneous_inverse (h : GroupQ) (x : I → Color) :
    simultaneous h⁻¹ (simultaneous h x) = x := by
  funext i
  rw [simultaneous_apply,simultaneous_apply,turn_inverse]

def simultaneousEquiv (h : GroupQ) : (I → Color) ≃L[ℝ] (I → Color) where
  toFun := simultaneous h
  invFun := simultaneous h⁻¹
  left_inv := simultaneous_inverse h
  right_inv := by
    intro x
    simpa only [inv_inv] using simultaneous_inverse h⁻¹ x
  map_add' := map_add (simultaneous h)
  map_smul' := map_smul (simultaneous h)
  continuous_toFun := (simultaneous h).continuous
  continuous_invFun := (simultaneous h⁻¹).continuous

variable [Fintype I]

theorem invariant_jet {F : (I → Color) → ℝ} (e : ∀ h, F ∘ simultaneous h =ᶠ[𝓝 0] F)
    (h : GroupQ) (d : ℕ) (X : Fin d → I → Color) :
    iteratedFDeriv ℝ d F 0 (fun i => simultaneous h (X i)) = iteratedFDeriv ℝ d F 0 X := by
  have m := (simultaneousEquiv (I := I) h).iteratedFDerivWithin_comp_right
    F uniqueDiffOn_univ (x := 0) (Set.mem_univ _) d
  rw [Set.preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ,map_zero] at m
  have n := ((e h).iteratedFDeriv (𝕜 := ℝ) d).eq_of_nhds
  have a := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin d => I → Color) ℝ => L X) n
  exact (congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin d => I → Color) ℝ => L X)
    m.symm).trans a

variable (pick : Energy.Lattice → Index → Option I) (F : Energy.Lattice → (I → Color) → ℝ)
  (d : ℕ)

theorem jetTensor_missing (v : Energy.Lattice) (q : Slots d) (i : Fin d)
    (e : pick v (q i).1 = none) : jetTensor pick F d v q = 0 := by
  unfold jetTensor
  have a := (iteratedFDeriv ℝ d (F v) 0).map_coord_zero
    (m := fun j => insertColour (pick v (q j).1) (axis (q j).2)) i (by rw [e,insert_none])
  rw [a,zero_div]

variable (g : ∀ v h, F v ∘ simultaneous h =ᶠ[𝓝 0] F v)
include g

theorem jetTensor_isotropic : Isotropic (jetTensor pick F d) := by
  intro v e X h
  rw [jetTensor_contract,jetTensor_contract]
  simp only [insert_rotation]
  rw [invariant_jet (g v) h d (fun i => insertColour (pick v (e i)) (X i))]

theorem jetTensor_linear : jetTensor pick F 1 = 0 := by
  funext v q
  rw [jetTensor,iteratedFDeriv_one_apply,invariant_fderiv_zero (g v)]
  simp

end KSVacuum.Haar.Forest.Rect.Mesh
