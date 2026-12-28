import KSVacuum.AngleSlots

/-!
# Euclidean norm in the independent terminal angles
-/

noncomputable section
open scoped Quaternion
open Finset
namespace KSVacuum.Weak.Coordinates
open Haar Hodge Axis
variable {L : ℕ} (hl : 0 < L) {ι : Type*} [Fintype ι]

theorem spatial_mass (z : Space hl ι) (j : ι) :
    totalMass L (spatial hl z j) =
      ∑ e : Free L, ‖angle hl z j (.inl e)‖^2 := by
  have he : totalMass L (spatial hl z j) =
      ∑ e : Edge L, ‖branchFill hl z j e‖^2 := by
    rw [Fintype.sum_prod_type]
    change _ = ∑ v : Sites L, ∑ i ∈ ({x,y} : Finset Axis), ‖branchFill hl z j (v,i)‖^2
    simp only [sum_insert (show x ∉ ({y} : Finset Axis) by simp),sum_singleton,sum_add_distrib]
    simp only [totalMass,mass,siteSum,component,spatial,index_lift]
  rw [he,← Fintype.sum_subtype_add_sum_subtype onTree]
  have h₁ (i : Branch L) : branchFill hl z j i.val = 0 := by rw [branchFill,dite_eq_left i.property]
  have h₂ (i : Free L) : branchFill hl z j i.val = angle hl z j (.inl i) := by
    rw [branchFill,dite_eq_right i.property]
  simp only [h₁,h₂,norm_zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero,zero_add]

theorem temporal_mass (z : Space hl ι) (j : ι) :
    mass L (temporal hl z j) =
      ∑ e : Time hl, ‖angle hl z j (.inr e)‖^2 := by
  simp only [mass,siteSum,temporal,index_lift]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v => v = origin hl)]
  have h₁ (i : {v : Sites L // v = origin hl}) : rootFill hl z j i.val = 0 := by
    rw [rootFill,dite_eq_left i.property]
  have h₂ (i : Time hl) : rootFill hl z j i.val = angle hl z j (.inr i) := by
    rw [rootFill,dite_eq_right i.property]
  simp only [h₁,h₂,norm_zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero,zero_add]

theorem slot_mass (z : Space hl ι) (j : ι) :
    totalMass L (spatial hl z j) + mass L (temporal hl z j) =
      ∑ s : Slot hl, ‖angle hl z j s‖^2 := by
  rw [spatial_mass,temporal_mass,Fintype.sum_sum_type]

theorem norm_sq (z : Space hl ι) :
    ‖z‖^2 = ∑ j, (totalMass L (spatial hl z j) + mass L (temporal hl z j)) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [slot_mass,angle_sq,Fintype.sum_prod_type]

def layers (τ : ι → ι) (O : ι → ℍ →ₗᵢ[ℝ] ℍ) : Layers (Space hl ι) L ι where
  spatial := spatial hl
  temporal := temporal hl
  next := τ
  twist := O
  norm := norm_sq hl
  periodic := spatial_periodic hl
  angular := spatial_angular hl
  tree := spatial_tree hl
  root := temporal_root hl

theorem angle_bound (z : Space hl ι) (j : ι) (s : Slot hl) : ‖angle hl z j s‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq hl]
  simp only [slot_mass]
  exact (single_le_sum (f := fun a => ‖angle hl z j a‖^2) (fun _ _ => sq_nonneg _)
    (mem_univ s)).trans (single_le_sum (f := fun i => ∑ a, ‖angle hl z i a‖^2)
      (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ j))

theorem spatial_bound (z : Space hl ι) (j : ι) (v : Site) (i : Axis) :
    ‖spatial hl z j v i‖ ≤ ‖z‖ := by
  unfold spatial branchFill
  split
  · simp
  · exact angle_bound _ _ _ _

theorem temporal_bound (z : Space hl ι) (j : ι) (v : Site) :
    ‖temporal hl z j v‖ ≤ ‖z‖ := by
  unfold temporal rootFill
  split
  · simp
  · exact angle_bound _ _ _ _

end KSVacuum.Weak.Coordinates
