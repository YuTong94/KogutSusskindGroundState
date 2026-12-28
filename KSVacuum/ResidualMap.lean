import KSVacuum.ResidualBasis

/-!
# The linear map B₀ onto the residual slots

The norm bounds for the transpose are proved directly by testing
against a preimage for the lower bound and against itself for the
upper bound.
-/

noncomputable section
open LinearMap
open scoped InnerProductSpace Quaternion
namespace KSVacuum.Initialization
open Oscillator Linear Hodge

variable {N : ℕ} (hn : 0 < N)

def B₀ : Space N →ₗ[ℝ] Residual N := (pack N).comp ((treeMap hn).comp (field hn))

theorem recover_tree (u : Space N) :
    unpack hn (B₀ hn u) = treeMap hn (field hn u) :=
  unpack_pack hn (periodic_treeMap hn (field_periodic hn u)) (treeMap_angular hn (field_angular hn u))
    (treeMap_zeroTree hn (field_angular hn u))

theorem forward (u : Space N) :
    ‖u‖^2 ≤ ‖B₀ hn u‖^2 ∧ ‖B₀ hn u‖^2 ≤ 50*(N:ℝ)^4 * ‖u‖^2 := by
  rw [← unpack_norm hn,recover_tree,← field_norm hn u]
  exact ⟨mass_treeMap_lower hn (field_orthogonal hn u),mass_treeMap_upper hn (field_periodic hn u)⟩

theorem onto : Function.Surjective (B₀ hn) := by
  intro z
  obtain ⟨h,k,g⟩ := unpack_mem hn z
  obtain ⟨A,⟨hp,ha,ho,e,_⟩,_⟩ := treeMap_inverse hn h k (g.fixed hn)
  obtain ⟨u,hu⟩ := field_all hn hp ha ho
  exact ⟨u,by rw [B₀,coe_comp,Function.comp_apply,coe_comp,Function.comp_apply,hu,e,pack_unpack]⟩

theorem bijective : Function.Bijective (B₀ hn) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,onto hn⟩
  intro u h
  have e := (forward hn u).1
  rw [h,norm_zero] at e
  exact norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq e (by norm_num)) (norm_nonneg _))

def coordinates : Space N ≃ₗ[ℝ] Residual N := LinearEquiv.ofBijective (B₀ hn) (bijective hn)

theorem transpose_lower (z : Residual N) : ‖z‖ ≤ ‖adjoint (B₀ hn) z‖ := by
  by_cases h : z = 0
  · simp [h]
  obtain ⟨u,rfl⟩ := onto hn z
  have k := norm_inner_le_norm (𝕜 := ℝ) (adjoint (B₀ hn) (B₀ hn u)) u
  rw [adjoint_inner_left,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),sq] at k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  exact k.trans (mul_le_mul_of_nonneg_left (le_of_sq_le_sq (forward hn u).1 (norm_nonneg _))
    (norm_nonneg _))

theorem transpose_upper (z : Residual N) :
    ‖adjoint (B₀ hn) z‖^2 ≤ 50*(N:ℝ)^4 * ‖z‖^2 := by
  let u := adjoint (B₀ hn) z
  by_cases h : u = 0
  · change ‖u‖^2 ≤ _
    rw [h,norm_zero]
    simp
    positivity
  have k := norm_inner_le_norm (𝕜 := ℝ) z (B₀ hn u)
  rw [← adjoint_inner_left] at k
  change ‖⟪u,u⟫_ℝ‖ ≤ _ at k
  rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _)] at k
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr h))
  change ‖u‖^2 * ‖u‖^2 ≤ _
  rw [← sq]
  apply (pow_le_pow_left₀ (sq_nonneg _) k 2).trans
  rw [mul_pow,mul_comm (50*_ : ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (forward hn u).2 (sq_nonneg _)

end KSVacuum.Initialization
