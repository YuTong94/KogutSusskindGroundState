import KSVacuum.SlabColumnMass

/-!
# Identity stencils for the unblocked spatial lattice
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab
variable {N : ℕ} [NeZero N]

def identityAxis : AxisMap 1 where
  admissible := Or.inl rfl
  t := id
  span j := by simp
  pos j _ := j
  inside j _ := by simp
  close j a := by
    have h : shift a = 0 := by unfold shift; omega
    simp [h]

theorem identity_sample (e : Bool) (u : ℤ → ℝ) (j : ℤ) :
    identityAxis.sample e u j = u j := by
  cases e <;> simp [AxisMap.sample,AxisMap.L,AxisMap.M,identityAxis,segment,avg_const]

theorem identity_read (e : Bool) (u : ZMod N → ℝ) :
    identityAxis.read e N N u = u := by
  funext i
  change identityAxis.sample e (cycle u) i.val = _
  rw [identity_sample]
  simp [cycle]

theorem identity_regular (N : ℕ) [NeZero N] : identityAxis.Regular N N where
  knot _ := rfl
  sample _ _ := rfl
  pitch j := by simp [identityAxis]
  straight j a := by simp [identityAxis]
  upper e u := by
    rw [identity_read,Nat.cast_one,one_mul]
    exact le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

theorem identity_kernel (e : Bool) (j x : ZMod N) :
    kernel1 identityAxis e j x = if j = x then 1 else 0 := by
  rw [kernel1,identity_read,Pi.single_apply]

theorem identity_mass (N : ℕ) [NeZero N] : ColumnMass identityAxis N N := by
  intro e x
  simp [identity_kernel]

theorem identity_kernel₂ (a b : Bool) (i x : ZMod N × ZMod N) :
    kernel2 identityAxis identityAxis a b i x = if i = x then 1 else 0 := by
  rw [kernel2,identity_kernel,identity_kernel,Nat.cast_one,one_mul]
  by_cases h : i = x
  · subst x; simp
  rw [ite_eq_right h]
  by_cases a : i.1 = x.1
  · have b : i.2 ≠ x.2 := fun e => h (Prod.ext a e)
    simp [b]
  simp [a]

theorem identity_scalar (v : Nodes N) : M identityAxis identityAxis N N v = v := by
  ext j
  rw [M_kernel]
  simp [identity_kernel₂,apply_ite,ite_mul]

theorem identity_field (v : Fields N) : L identityAxis identityAxis N N v = v := by
  ext ⟨a,j⟩
  rw [L_kernel]
  simp [identity_kernel₂,apply_ite,ite_mul]

end KSVacuum.Uneven.Slab
