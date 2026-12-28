import KSVacuum.SlabSpaces

/-!
# Identifying the adjoint of the full gradient with the spectral divergence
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

def G (k : ℕ) (D : ℂ) (N : ℕ) : Nodes N →ₗ[ℂ] Fields N :=
  (field N).symm.toLinearMap.comp ((grad k D N).comp (node N).toLinearMap)

def A (k : ℕ) (D : ℂ) (c t : ℝ) (N : ℕ) [NeZero N] : Fields N →ₗ[ℂ] Fields N :=
  (field N).symm.toLinearMap.comp ((factor k D c t N).comp (field N).toLinearMap)

omit [NeZero N] in
theorem G_apply (k : ℕ) (D : ℂ) (v : Nodes N) :
    field N (G k D N v) = gradient k D (node N v) :=
  LinearEquiv.apply_symm_apply _ _

theorem A_apply (k : ℕ) (D : ℂ) (c t : ℝ) (v : Fields N) :
    field N (A k D c t N v) = factor k D c t N (field N v) :=
  LinearEquiv.apply_symm_apply _ _

theorem AG (k : ℕ) (D : ℂ) (c t : ℝ) (v : Nodes N) :
    A k D c t N (G k D N v) = 0 := by
  apply (field N).injective
  rw [A_apply,G_apply,factor_gradient,map_zero]

theorem G_adjoint (k : ℕ) (D : ℂ) (v : Fields N) :
    node N (adjoint (G k D N) v) = divergence k D N (field N v) := by
  apply (node N).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply ext_inner_left ℂ
  intro w
  have z : (N:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne N)
  apply mul_left_cancel₀ z
  rw [adjoint_inner_right,field_frequency,G_apply,node_inner,LinearEquiv.apply_symm_apply,
    ← spectrum_pair,spectrum_divergence]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [modes_gradient]
  simp only [dot,Pi.smul_apply,smul_eq_mul,map_mul]
  ring

theorem adjoint_norm (k : ℕ) (D : ℂ) (v : Fields N) :
    ‖adjoint (G k D N) v‖^2 ≤ variation k (field N v) + ‖D‖^2 * ‖v‖^2 := by
  rw [node_norm,G_adjoint,field_norm]
  exact divergence_bound _ _ _

theorem A_norm (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (k : ℕ) (D : ℂ) (v : Fields N) :
    ‖A k D c t N v‖^2 ≤ scale c * (variation k (field N v) + ‖D‖^2 * ‖v‖^2) := by
  rw [field_norm,A_apply,field_norm]
  exact energy_upper hc ht _ _ _

end KSVacuum.Uneven.Slab
