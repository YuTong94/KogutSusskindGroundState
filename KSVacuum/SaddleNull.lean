import KSVacuum.SaddleLifts

/-!
# Poincaré and the distance to the gauge orbit, in Euclidean coordinates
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

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

omit [NeZero N] [NeZero m] in
theorem null_M (v : Nodes N) (e : M g f N m v = 0) :
    complexify (average g f false false N m) (node N v) = 0 := by
  have z := M_apply (m := m) g f v
  rw [e,map_zero] at z
  exact (smul_eq_zero.mp z.symm).resolve_left (k_ne g)

omit [NeZero N] [NeZero m] in
theorem null_L (v : Fields N) (e : L g f N m v = 0) :
    readout g f N m (field N v) = 0 := by
  have z := L_apply (m := m) g f v
  rw [e,map_zero] at z
  exact (smul_eq_zero.mp z.symm).resolve_left (k_ne g)

include h p'

theorem scalar_control (D : ℂ) (v : Nodes N) (e : M g f N m v = 0) :
    ‖v‖ ≤ 100 * ‖G k D N v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,node_norm,field_norm,G_apply]
  linarith only [kernel_poincare h p' D (node N v) (null_M v e),
    volume_nonneg (gradient k D (node N v))]

include a in
theorem gauge_control (v : Fields N) (e : L g f N m v = 0) :
    ∃ w : Nodes N, M g f N m w = 0 ∧ ‖v - G k D N w‖ ≤ K B * ‖A k D c t N v‖ := by
  obtain ⟨u,r,s⟩ := kernel_distance h p' a.length a.cosine D (field N v) (null_L v e)
  refine ⟨(node N).symm u,?_,?_⟩
  · apply (node m).injective
    rw [M_apply,LinearEquiv.apply_symm_apply,r,smul_zero,map_zero]
  apply le_of_sq_le_sq _ (mul_nonneg (K_nonneg _) (norm_nonneg _))
  rw [mul_pow,a.K_sq,field_norm,map_sub,G_apply,LinearEquiv.apply_symm_apply,field_norm,A_apply]
  exact s.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a.aspect (by have := liftCost_pos; positivity)) (volume_nonneg _))

theorem M_norm (v : Nodes N) : ‖M g f N m v‖ ≤ 3 * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [M_bound h p' v]

theorem L_norm (v : Fields N) : ‖L g f N m v‖ ≤ 3 * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [L_bound h p' v]

end KSVacuum.Uneven.Slab
