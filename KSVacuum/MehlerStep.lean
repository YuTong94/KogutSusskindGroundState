import KSVacuum.ModeWeights

/-!
# Exact diagonalization problem for one pin and free step

After changing each free coordinate by the square root of
sinh(δω)/(δω), the mixed term in the exponent is Euclidean. The
remaining quadratic form is a symmetric rank-six update.
-/

noncomputable section
open Real Finset
namespace KSVacuum.Oscillator.Mesh
open Hodge LinearMap
open scoped InnerProductSpace

variable {N M m : ℕ} (hn : 0 < N) (r : Plan N M)
  {δ α x y : ℝ}

def length (δ : ℝ) (i : Index N) := δ * freq hn r 0 i

def spread (δ : ℝ) := scale (basis hn r 0) (fun i => √(ratio (length hn r δ i)))

def free (δ : ℝ) := scale (basis hn r 0) (fun i => cosh (length hn r δ i))

def step (δ α : ℝ) := free hn r δ + (α*δ^2/2) •
  ((spread hn r δ).comp ((pinOperator hn r).comp (spread hn r δ)))

theorem pin_symmetric : (pinOperator hn r).IsSymmetric :=
  (isSymmetric_adjoint_comp_self _).add (isSymmetric_adjoint_comp_self _)

theorem spread_symm (δ : ℝ) : (spread hn r δ).IsSymmetric := scale_symm _ _

theorem step_symm (δ α : ℝ) : (step hn r δ α).IsSymmetric := by
  apply (scale_symm _ _).add
  apply IsSymmetric.smul (by simp)
  intro u v
  simp only [comp_apply]
  rw [spread_symm hn r δ,pin_symmetric hn r,spread_symm hn r δ]

theorem step_form (δ α : ℝ) (v : Space N) :
    ⟪v,step hn r δ α v⟫_ℝ = ⟪v,free hn r δ v⟫_ℝ +
      α*δ^2/2 * pinMass r (field hn (spread hn r δ v)) := by
  rw [step,LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,real_inner_smul_right,
    comp_apply,comp_apply,← spread_symm hn r δ,pinOperator_energy]

theorem free_form (δ : ℝ) (v : Space N) :
    ⟪v,free hn r δ v⟫_ℝ = averageFreq (basis hn r 0) (fun i => cosh (length hn r δ i)) v :=
  scale_form _ _ _

theorem free_ge (δ : ℝ) (v : Space N) : ‖v‖^2 ≤ ⟪v,free hn r δ v⟫_ℝ := by
  rw [free_form,averageFreq,← parseval (basis hn r 0)]
  exact sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _) (one_le_cosh _)

theorem step_ge (δ : ℝ) (ha : 0 ≤ α) (v : Space N) :
    ⟪v,free hn r δ v⟫_ℝ ≤ ⟪v,step hn r δ α v⟫_ℝ := by
  rw [step_form]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (pinMass_nonneg _ _))

theorem length_ge (hd : 0 < δ) (i : Index N) : 0 ≤ length hn r δ i :=
  mul_nonneg hd.le (freq_nonneg _ _ _ _)

theorem spread_error (hd : 0 < δ) (v : Space N) :
    ‖spread hn r δ v - v‖^2 ≤ ⟪v,free hn r δ v⟫_ℝ - ‖v‖^2 := by
  rw [free_form,averageFreq,← parseval (basis hn r 0),← parseval (basis hn r 0) v,
    ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [inner_sub_left,spread,scale_coeff,← sub_one_mul,mul_pow,← sub_one_mul]
  exact mul_le_mul_of_nonneg_right (ratio_error (length_ge hn r hd i)) (sq_nonneg _)

theorem free_control (hd : 0 < δ) (v : Space N) :
    δ^2/2 * stiffness r 0 (field hn v) ≤ ⟪v,free hn r δ v⟫_ℝ - ‖v‖^2 := by
  rw [free_form,averageFreq,← parseval (basis hn r 0),← sum_sub_distrib,diagonal hn r le_rfl,
    Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have h := cosh_lower (length_ge hn r hd i)
  unfold length at *
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ⟪v,basis hn r 0 i⟫_ℝ)]

end KSVacuum.Oscillator.Mesh
