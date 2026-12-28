import KSVacuum.Multiplier

/-!
# Operator realization and norm bound for the multiplier in (1)
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar
variable {N m : ℕ} (hn : 0 < N) (hm : 1 < m) {x u : ℝ}

def magneticOp : Hilbert N →L[ℂ] Hilbert N :=
  (⟨mag hn,mag_measurable hn,fun z => (abs_of_nonneg (mag_bounds hn z).1).le.trans
    (mag_bounds hn z).2⟩ : Multiplier (Config N) (8*(N:ℝ)^4)).op (law N)

def pinOp : Hilbert N →L[ℂ] Hilbert N :=
  (⟨pin hn hm,pin_measurable hn hm,fun z => (abs_of_nonneg (pin_bounds hn hm z).1).le.trans
    (pin_bounds hn hm z).2⟩ : Multiplier (Config N) 16).op (law N)

def multiplier (x u : ℝ) : Hilbert N →L[ℂ] Hilbert N :=
  (x:ℂ)⁻¹ • (magneticOp hn + (u:ℂ) • pinOp hn hm)

theorem multiplier_apply (x u : ℝ) (v : Hilbert N) :
    multiplier hn hm x u v = (x:ℂ)⁻¹ • (magneticOp hn v + (u:ℂ) • pinOp hn hm v) := rfl

def budget (N : ℕ) (x : ℝ) := (8*(N:ℝ)^4 + 16)/x

theorem magneticOp_norm : ‖magneticOp hn‖ ≤ 8*(N:ℝ)^4 :=
  Multiplier.norm_bound _ _ (by positivity)

theorem pinOp_norm : ‖pinOp hn hm‖ ≤ 16 := Multiplier.norm_bound _ _ (by norm_num)

theorem multiplier_norm (hx : 0 < x) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ‖multiplier hn hm x u‖ ≤ budget N x := by
  rw [multiplier,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hx.le,
    budget,div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (magneticOp_norm hn) ?_)) (by positivity)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hu]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu').trans (pinOp_norm hn hm)

theorem endpoint_norm (hx : 0 < x) : ‖multiplier hn hm x 0‖ ≤ 8*(N:ℝ)^4/x := by
  have e : multiplier hn hm x 0 = (x:ℂ)⁻¹ • magneticOp hn := by
    ext1 v
    rw [multiplier_apply,Complex.ofReal_zero,zero_smul,add_zero]
    rfl
  rw [e,norm_smul,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg hx.le,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (magneticOp_norm hn) (by positivity)

theorem mag_symmetric : (magneticOp hn).toLinearMap.IsSymmetric := Multiplier.symmetric _ _

theorem pin_symmetric : (pinOp hn hm).toLinearMap.IsSymmetric := Multiplier.symmetric _ _

theorem multiplier_symmetric (x u : ℝ) :
    (multiplier hn hm x u).toLinearMap.IsSymmetric := by
  intro v w
  have a : ⟪magneticOp hn v,w⟫_ℂ = ⟪v,magneticOp hn w⟫_ℂ := mag_symmetric hn v w
  have b : ⟪pinOp hn hm v,w⟫_ℂ = ⟪v,pinOp hn hm w⟫_ℂ := pin_symmetric hn hm v w
  simp only [ContinuousLinearMap.coe_coe,multiplier_apply,inner_smul_left,inner_add_left,inner_add_right,inner_smul_right,
    map_inv₀,Complex.conj_ofReal,a,b]

theorem mag_form (v : Hilbert N) : ⟪v,magneticOp hn v⟫_ℂ = (expectation (mag hn) v : ℂ) :=
  Multiplier.quadratic _ _

theorem pin_form (v : Hilbert N) : ⟪v,pinOp hn hm v⟫_ℂ = (expectation (pin hn hm) v : ℂ) :=
  Multiplier.quadratic _ _

theorem multiplier_form (x u : ℝ) (v : Hilbert N) :
    ⟪v,multiplier hn hm x u v⟫_ℂ =
      (((expectation (mag hn) v + u*expectation (pin hn hm) v)/x:ℝ):ℂ) := by
  rw [multiplier_apply,inner_smul_right,inner_add_right,inner_smul_right,
    mag_form,pin_form,div_eq_inv_mul]
  push_cast
  rfl

theorem multiplier_positive (hx : 0 < x) (hu : 0 ≤ u) (v : Hilbert N) :
    0 ≤ (⟪v,multiplier hn hm x u v⟫_ℂ).re := by
  rw [multiplier_form,Complex.ofReal_re]
  exact div_nonneg (add_nonneg (magnetic_energy hn v).1
    (mul_nonneg hu (pin_energy hn hm v).1)) hx.le

theorem form_eq {j : Sector} (x u : ℝ) (v : States hn j) :
    form hn hm j x u v = x/2*casimir v + (⟪v.val,multiplier hn hm x u v.val⟫_ℂ).re := by
  rw [multiplier_form,Complex.ofReal_re,form]

end KSVacuum.Physical
