import KSVacuum.PhysicalPinnedIsolation

/-!
# The bottom eigenspace of the pinned Hamiltonian is a complex line
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.FixedBox.Resolution

open UniformGap (Domain Space includeState)
variable {m N : ℕ} [NeZero N] {x u : ℝ} {hm : 1 < m} (d : Resolution hm N x u)

/-- There is one ground-state line in the ambient invariant Hilbert space. -/
theorem simple (gap : E₀ hm N x u < E₁ hm N x u) (v : Space N) :
    (v,(E₀ hm N x u : ℂ) • v) ∈ d.hamiltonian.graph ↔
      ∃ c : ℂ, v = c • d.basis 0 := by
  rw [d.lowest.1] at gap ⊢
  rw [d.lowest.2] at gap
  rw [d.coefficients]
  constructor
  · intro h
    refine ⟨⟪d.basis 0,v⟫_ℂ,EnergyBasis.determined d.basis ?_⟩
    intro i
    rw [inner_smul_right (𝕜 := ℂ) (E := Space N)]
    by_cases hi : i = 0
    · rw [hi,inner_self_eq_norm_sq_to_K,d.basis.orthonormal.norm_eq_one]
      simp
    have e := h i
    rw [inner_smul_right (𝕜 := ℂ) (E := Space N)] at e
    have a := gap.trans_le (d.S.ordered (show 1 ≤ i by omega))
    have ne : (d.S.level 0 : ℂ) ≠ (d.S.level i : ℂ) := by exact_mod_cast a.ne
    rw [d.basis.orthonormal.inner_eq_zero hi,mul_zero]
    exact (mul_eq_zero.mp (show ((d.S.level 0 : ℂ) - (d.S.level i : ℂ)) *
      ⟪d.basis i,v⟫_ℂ = 0 by rw [sub_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr ne)
  rintro ⟨c,rfl⟩ i
  have h := (d.coefficients _ _).mp (d.eigenmode 0) i
  rw [inner_smul_right (𝕜 := ℂ) (E := Space N)] at h
  rw [inner_smul_right (𝕜 := ℂ) (E := Space N),inner_smul_right (𝕜 := ℂ) (E := Space N),mul_left_comm,h,mul_left_comm]

end KSVacuum.Physical.FixedBox.Resolution
