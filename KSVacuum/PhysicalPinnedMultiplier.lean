import KSVacuum.PhysicalPinnedOperator

/-!
# Bounded multipliers of a complete orthonormal system
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.EnergyBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : HilbertBasis ℕ ℂ E) (levels : ℕ → ℝ)

/-- A bound on the coefficients gives the same operator norm bound
on the entire Hilbert space. -/
theorem multiplier_exists (f : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) :
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ C ∧ ∀ y i, ⟪b i,T y⟫_ℂ = f i * ⟪b i,y⟫_ℂ := by
  have hb (v : E) (i : ℕ) :
      ‖f i * b.repr v i‖ ≤ ‖((C:ℂ) • b.repr v) i‖ := by
    change ‖f i * b.repr v i‖ ≤ ‖(C:ℂ) * b.repr v i‖
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
  let T (v : E) := b.repr.symm ⟨fun i => f i * b.repr v i,
    (lp.memℓp ((C:ℂ) • b.repr v)).mono' (hb v)⟩
  have ht (v : E) (i : ℕ) : ⟪b i,T v⟫_ℂ = f i * ⟪b i,v⟫_ℂ := by
    rw [← b.repr_apply_apply,← b.repr_apply_apply v]
    dsimp only [T]
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  let R : E →ₗ[ℂ] E := {
    toFun := T
    map_add' := by
      intro v w
      apply determined b
      intro i
      rw [ht,inner_add_right,inner_add_right,ht,ht,mul_add]
    map_smul' := by
      intro a v
      apply determined b
      intro i
      simp only [RingHom.id_apply,ht,inner_smul_right]
      exact mul_left_comm _ _ _ }
  have hr (v : E) : ‖R v‖ ≤ C * ‖v‖ := by
    change ‖T v‖ ≤ _
    dsimp only [T]
    rw [LinearIsometryEquiv.norm_map]
    refine (lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
      (y := (C:ℂ) • b.repr v) (hb v)).trans ?_
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hC,LinearIsometryEquiv.norm_map]
  exact ⟨R.mkContinuous C hr,ContinuousLinearMap.opNorm_le_bound _ hC hr,ht⟩

end KSVacuum.Physical.EnergyBasis
