import KSVacuum.VarianceRootDeckRows
import KSVacuum.VarianceSymmetryJets

/-!
# Translation of the actual nontree slot impulses used in finite Taylor extraction
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {n m l d L : ℕ} {v u : Energy.Lattice} {e : Index}

def shiftAngles (z : Vert n m l) : (Edge n m l → Color) ≃L[ℝ] (Edge n m l → Color) where
  toFun X := fun e => X (e.1+z,e.2)
  invFun X := fun e => X (e.1-z,e.2)
  left_inv X := by funext e; simp only [sub_add_cancel,Prod.mk.eta]
  right_inv X := by funext e; simp only [add_sub_cancel_right,Prod.mk.eta]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun e => continuous_apply (e.1+z,e.2)
  continuous_invFun := continuous_pi fun e => continuous_apply (e.1-z,e.2)

theorem project_plus (n m l : ℕ) (v u : Energy.Lattice) :
    project n m l (v+u) = project n m l v + project n m l u := by
  simp only [TreeChart.project,Prod.fst_add,Prod.snd_add,Int.cast_add]
  rfl

theorem distance_offset (v u : Energy.Lattice) (e : Index) :
    Series.distance (v+u) (Energy.offset u e) = Series.distance v e := by
  unfold Series.distance
  rw [offset_displacement]
  rfl

theorem translate_impulse (n m l L : ℕ) (v u : Energy.Lattice) (e : Index) (y : Color) :
    shiftAngles (project n m l u)
      (insertColour (treePick n m l L (v+u) (Energy.offset u e)) y) =
      insertColour (treePick n m l L v e) y := by
  have a : Energy.Flow.origin (Energy.offset u e) = Energy.Flow.origin e + u := rfl
  have b : (Energy.offset u e).2.1 = e.2.1 := rfl
  funext i
  change insertColour _ _ (i.1+project n m l u,i.2) = _
  simp only [treePick,distance_offset,offset_displacement,b,insertColour]
  rw [a,project_plus]
  rcases i with ⟨x,j⟩
  split <;> simp

variable [NeZero n] [NeZero m] [NeZero l]

theorem translate_jet {F : Energy.Lattice → (Edge n m l → Color) → ℝ}
    (h : F v ∘ shiftAngles (project n m l u) =ᶠ[𝓝 0] F (v+u)) (q : Slots d) :
    jetTensor (treePick n m l L) F d (v+u) (offsetSlots u d q) =
      jetTensor (treePick n m l L) F d v q := by
  let z := shiftAngles (project n m l u)
  have a := z.iteratedFDerivWithin_comp_right (F v) uniqueDiffOn_univ (x := 0) (Set.mem_univ _) d
  rw [Set.preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ,map_zero] at a
  have b := (h.iteratedFDeriv (𝕜 := ℝ) d).eq_of_nhds
  unfold jetTensor
  rw [← b,a,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [offsetSlots_apply,z,ContinuousLinearEquiv.coe_coe,translate_impulse]

end KSVacuum.Haar.Forest.Rect.Mesh
