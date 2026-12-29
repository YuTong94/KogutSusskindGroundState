import KSVacuum.PhysicalUniformGap
import KSVacuum.PhysicalUniformComplete

/-!
# The uniform energy estimate relative to the physical vacuum line
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum.Physical.UniformGap

variable {N : ℕ} [NeZero N] {x : ℝ}

private theorem remainder_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : H} (hv : ‖v‖ = 1) (w : H) :
    ‖w - ⟪v,w⟫_ℂ • v‖^2 = ‖w‖^2 - ‖⟪v,w⟫_ℂ‖^2 := by
  have e : ⟪⟪v,w⟫_ℂ • v,w - ⟪v,w⟫_ℂ • v⟫_ℂ = 0 := by
    rw [inner_smul_left (𝕜 := ℂ) v,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hv]
    simp
  have a := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ e
  rw [add_sub_cancel,norm_smul,hv,mul_one] at a
  rw [sq,sq,sq,a]
  ring

/-- An energy excess controls the squared distance to the vacuum line.
Both norms are inherited from the full product Haar space. -/
theorem Resolution.excess (d : Resolution N x) {γ : ℝ} (b : γ ≤ E₁ N x - E₀ N x)
    (w : Domain N) :
    γ * ‖w - ⟪d.modes.v 0,w⟫_ℂ • d.modes.v 0‖^2 ≤
      quadratic N x w - E₀ N x * ‖w‖^2 := by
  refine (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans ?_
  rw [remainder_sq (d.modes.orth.norm_eq_one 0),d.lowest.1,d.lowest.2]
  exact le_sub_iff_add_le'.mpr (d.modes.discrete.spectral w)

theorem uniform_vacuum {x₀ X : ℝ} (hx₀ : 0 < x₀) (hX : x₀ ≤ X) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      ∀ x ∈ Set.Icc x₀ X, ∃ v : Domain N, ‖v‖ = 1 ∧ quadratic N x v = E₀ N x ∧
        (∀ w : Domain N, γ * ‖w - ⟪v,w⟫_ℂ • v‖^2 ≤ quadratic N x w - E₀ N x * ‖w‖^2) ∧
        ∀ w : Domain N, quadratic N x w = E₀ N x * ‖w‖^2 → w = ⟪v,w⟫_ℂ • v := by
  obtain ⟨γ,hγ,b⟩ := theorem_one hx₀ hX
  refine ⟨γ,hγ,?_⟩
  intro N _ f e x h
  obtain ⟨d⟩ := resolution (by omega : 2 ≤ N) (hx₀.trans_le h.1)
  have t := d.excess (b N f e x h)
  refine ⟨d.modes.v 0,d.modes.orth.norm_eq_one 0,
    d.modes.discrete.ground_energy.trans d.lowest.1.symm,t,?_⟩
  intro w hw
  have k := t w
  rw [hw,sub_self] at k
  by_contra hn
  have u := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  exact (not_lt_of_ge k) (mul_pos hγ (pow_pos u 2))

end KSVacuum.Physical.UniformGap
