import KSVacuum.SlabAdjoint

/-!
# Implementation of the constraints in Euclidean coordinates

The fine vector representing a physical field Y is Y/K. Consequently
readout on Euclidean vectors includes K and extension includes its reciprocal.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

def M (g f : AxisMap k) (N m : ℕ) : Nodes N →ₗ[ℂ] Nodes m :=
  (k:ℂ) • ((node m).symm.toLinearMap.comp
    ((complexify (average g f false false N m)).comp (node N).toLinearMap))

def L (g f : AxisMap k) (N m : ℕ) : Fields N →ₗ[ℂ] Fields m :=
  (k:ℂ) • ((field m).symm.toLinearMap.comp
    ((readout g f N m).comp (field N).toLinearMap))

def R₀ (g f : AxisMap k) (m N : ℕ) [NeZero m] : Nodes m →ₗ[ℂ] Nodes N :=
  (k:ℂ)⁻¹ • ((node N).symm.toLinearMap.comp
    ((complexify (extend g f false false m N)).comp (node m).toLinearMap))

def R (g f : AxisMap k) (m N : ℕ) [NeZero m] : Fields m →ₗ[ℂ] Fields N :=
  (k:ℂ)⁻¹ • ((field N).symm.toLinearMap.comp
    ((extension g f m N).comp (field m).toLinearMap))

omit [NeZero m] [NeZero N] in
theorem M_apply (g f : AxisMap k) (v : Nodes N) :
    node m (M g f N m v) = (k:ℂ) • complexify (average g f false false N m) (node N v) := by
  simp only [M,LinearMap.smul_apply,comp_apply,LinearEquiv.coe_toLinearMap,map_smul,
    LinearEquiv.apply_symm_apply]

omit [NeZero m] [NeZero N] in
theorem L_apply (g f : AxisMap k) (v : Fields N) :
    field m (L g f N m v) = (k:ℂ) • readout g f N m (field N v) := by
  simp only [L,LinearMap.smul_apply,comp_apply,LinearEquiv.coe_toLinearMap,map_smul,
    LinearEquiv.apply_symm_apply]

omit [NeZero N] in
theorem R₀_apply (g f : AxisMap k) (v : Nodes m) :
    node N (R₀ g f m N v) = (k:ℂ)⁻¹ • complexify (extend g f false false m N) (node m v) := by
  simp only [R₀,LinearMap.smul_apply,comp_apply,LinearEquiv.coe_toLinearMap,map_smul,
    LinearEquiv.apply_symm_apply]

omit [NeZero N] in
theorem R_apply (g f : AxisMap k) (v : Fields m) :
    field N (R g f m N v) = (k:ℂ)⁻¹ • extension g f m N (field m v) := by
  simp only [R,LinearMap.smul_apply,comp_apply,LinearEquiv.coe_toLinearMap,map_smul,
    LinearEquiv.apply_symm_apply]

theorem k_ne (g : AxisMap k) : (k:ℂ) ≠ 0 := by have := g.large; positivity

omit [NeZero N] in
theorem gradient_smul (k : ℕ) (D b : ℂ) (v : CPlane N) :
    gradient k D (b • v) = b • gradient k D v := map_smul (grad k D N) b v

include h p'

theorem MR (v : Nodes m) : M g f N m (R₀ g f m N v) = v := by
  apply (node m).injective
  rw [M_apply,R₀_apply,map_smul,complex_inverse h.toRepeats p'.toRepeats,
    smul_inv_smul₀ (k_ne g)]

theorem LR (v : Fields m) : L g f N m (R g f m N v) = v := by
  apply (field m).injective
  rw [L_apply,R_apply,map_smul,recover h.toRepeats p'.toRepeats,smul_inv_smul₀ (k_ne g)]

theorem LG (D : ℂ) (v : Nodes N) :
    L g f N m (G k D N v) = G 1 D m (M g f N m v) := by
  apply (field m).injective
  rw [L_apply,G_apply,G_apply,M_apply,gradient_smul,read_gradient h.toRepeats p'.toRepeats]

theorem GR (D : ℂ) (v : Nodes m) :
    G k D N (R₀ g f m N v) = R g f m N (G 1 D m v) := by
  apply (field N).injective
  rw [R_apply,G_apply,G_apply,R₀_apply,gradient_smul,write_gradient h.toRepeats p'.toRepeats]

end KSVacuum.Uneven.Slab
