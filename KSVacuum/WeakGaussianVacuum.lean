import KSVacuum.WeakGaussianBasis

/-!
# Energy above the pinned vacuum controls distance from its complex line
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical InnerProductSpace Quaternion
namespace KSVacuum.Physical.FixedBox

variable {m N : ℕ} [NeZero N] {x u : ℝ}

variable {hm : 1 < m} {γ : ℝ}

private theorem distance_to_line {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : H} (hv : ‖v‖ = 1) (w : H) :
    ‖w - ⟪v,w⟫_ℂ • v‖^2 = ‖w‖^2 - ‖⟪v,w⟫_ℂ‖^2 := by
  have e : ⟪⟪v,w⟫_ℂ • v,w - ⟪v,w⟫_ℂ • v⟫_ℂ = 0 := by
    rw [inner_smul_left (𝕜 := ℂ) v,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hv]
    simp
  have a := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ e
  rw [add_sub_cancel,norm_smul,hv,mul_one] at a
  rw [sq,sq,sq,a]
  ring

theorem Resolution.excess (d : Resolution hm N x u) (b : γ ≤ E₁ hm N x u - E₀ hm N x u)
    (w : UniformGap.Domain N) :
    γ * ‖w - ⟪d.modes.v 0,w⟫_ℂ • d.modes.v 0‖^2 ≤
      family hm N x u w - E₀ hm N x u * ‖w‖^2 := by
  refine (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans ?_
  rw [distance_to_line (d.modes.orth.norm_eq_one 0),d.lowest.1,d.lowest.2]
  exact le_sub_iff_add_le'.mpr (d.modes.discrete.spectral w)

theorem Resolution.unique (d : Resolution hm N x u) (p : 0 < γ)
    (b : γ ≤ E₁ hm N x u - E₀ hm N x u) (w : UniformGap.Domain N)
    (e : family hm N x u w = E₀ hm N x u * ‖w‖^2) :
    w = ⟪d.modes.v 0,w⟫_ℂ • d.modes.v 0 := by
  have h := d.excess b w
  rw [e,sub_self] at h
  by_contra hn
  exact (not_lt_of_ge h) (mul_pos p (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2))

/-- One normalized vector, the weak eigenvalue equation, the quantitative
spectral inequality and uniqueness of the minimizing line. -/
def Vacuum (hm : 1 < m) (N : ℕ) [NeZero N] (x u γ : ℝ) : Prop :=
  ∃ v : UniformGap.Domain N, ‖v‖ = 1 ∧ family hm N x u v = E₀ hm N x u ∧
    (∀ w : UniformGap.Domain N, pair hm x u w v = (E₀ hm N x u : ℂ) * ⟪w,v⟫_ℂ) ∧
    (∀ w : UniformGap.Domain N, γ * ‖w - ⟪v,w⟫_ℂ • v‖^2 ≤
      family hm N x u w - E₀ hm N x u * ‖w‖^2) ∧
    ∀ w : UniformGap.Domain N, family hm N x u w = E₀ hm N x u * ‖w‖^2 → w = ⟪v,w⟫_ℂ • v

theorem Resolution.vacuum (d : Resolution hm N x u) (p : 0 < γ)
    (b : γ ≤ E₁ hm N x u - E₀ hm N x u) : Vacuum hm N x u γ := by
  refine ⟨d.modes.v 0,d.modes.orth.norm_eq_one 0,
    d.modes.discrete.ground_energy.trans d.lowest.1.symm,?_,d.excess b,d.unique p b⟩
  intro w
  rw [d.lowest.1,d.equation]

theorem vacuum_of_gap (f : 4 ≤ N) (hx : 0 < x) (hu : 0 ≤ u)
    (p : 0 < γ) (b : γ ≤ E₁ hm N x u - E₀ hm N x u) : Vacuum hm N x u γ := by
  obtain ⟨d⟩ := resolution hm (by omega : 2 ≤ N) hx hu
  exact d.vacuum p b

end KSVacuum.Physical.FixedBox
