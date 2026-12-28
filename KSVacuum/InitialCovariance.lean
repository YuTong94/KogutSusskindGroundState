import KSVacuum.InverseFrequency

/-!
# Residual Gaussian covariance in §7.2

Combine the lower and upper frequency estimates with the two-sided
norm bounds for the adjoint tree map.
-/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace KSVacuum.Initialization

structure Range {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (l u : ℝ) : Prop where
  pos : 0 < l
  symm : T.IsSymmetric
  lower : ∀ z, l*‖z‖^2 ≤ ⟪z,T z⟫_ℝ
  upper : ∀ z, ⟪z,T z⟫_ℝ ≤ u*‖z‖^2

variable {N m : ℕ} (hn : 0 < N) (hm : 1 < m)

def covariance (x : ℝ) : Residual N →ₗ[ℝ] Residual N :=
  (x/2) • (B₀ hn).comp ((inverseRoot hn (Plan.manuscript m hm N).2).comp (adjoint (B₀ hn)))

theorem covariance_pair (x : ℝ) (w z : Residual N) :
    ⟪w,covariance hn hm x z⟫_ℝ = x/2 *
      ⟪adjoint (B₀ hn) w,inverseRoot hn (Plan.manuscript m hm N).2 (adjoint (B₀ hn) z)⟫_ℝ := by
  rw [covariance,LinearMap.smul_apply,real_inner_smul_right,coe_comp,Function.comp_apply,
    ← adjoint_inner_left]
  rfl

theorem covariance_symmetric (x : ℝ) : (covariance hn hm x).IsSymmetric := by
  intro u v
  rw [real_inner_comm,covariance_pair,covariance_pair,← root_symm,real_inner_comm]

def low (m N : ℕ) (x : ℝ) := x/2*((3+6*(m:ℝ))*N)⁻¹
def high (N : ℕ) (x : ℝ) := 125/2*x*(N:ℝ)^4

theorem covariance_range {x : ℝ} (hx : 0 < x) :
    Range (covariance hn hm x) (low m N x) (high N x) := by
  refine ⟨by unfold low; positivity,covariance_symmetric hn hm x,?_,?_⟩
  · intro z
    rw [covariance_pair,low,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (half_pos hx).le
    apply le_trans _ (inverse_bounds hn m hm (adjoint (B₀ hn) z)).1
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (transpose_lower hn z) _) (by positivity)
  intro z
  rw [covariance_pair]
  apply (mul_le_mul_of_nonneg_left (inverse_bounds hn m hm (adjoint (B₀ hn) z)).2
    (half_pos hx).le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (transpose_upper hn z)
    (by norm_num : (0:ℝ) ≤ 5/2)) (half_pos hx).le).trans_eq
  unfold high
  ring

end KSVacuum.Initialization
