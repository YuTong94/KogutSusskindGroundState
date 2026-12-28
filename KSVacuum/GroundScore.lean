import KSVacuum.OscillatorForm

/-!
# The logarithmic derivative of the correlated Gaussian
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
open scoped InnerProductSpace
namespace KSVacuum.Well
open Initialization Oscillator

variable {N m : ℕ} (hn : 0 < N) (hm : 1 < m) {x l u : ℝ} {f : Residual N → ℂ}

local notation "R₀" => Sigma.snd (Plan.manuscript m hm N)
local notation "β₀" => basis hn R₀ 1
local notation "ω₀" => freq hn R₀ 1

variable (r : Range (covariance hn hm x) l u)

theorem factor_symm (y z : Residual N) :
    ⟪r.factor y,z⟫_ℝ = ⟪y,r.factor z⟫_ℝ := by
  obtain ⟨w,rfl⟩ := r.factor.surjective z
  rw [r.square]
  exact r.sqrt_pair y w

theorem score_covariance (hx : 0 < x) (z : Residual N) (i : Index N) :
    2 * score hn hm x i (covariance hn hm x z) = ⟪z,line hn hm i⟫_ℝ := by
  have e : (coordinates hn).symm (covariance hn hm x z) =
      (x/2) • inverseRoot hn R₀ (LinearMap.adjoint (B₀ hn) z) := by
    change (coordinates hn).symm ((x/2) • coordinates hn _) = _
    rw [map_smul,LinearEquiv.symm_apply_apply]
    rfl
  have w : 0 < ω₀ i := lt_of_lt_of_le (by norm_num) (omega_min hn hm i)
  let a := LinearMap.adjoint (B₀ hn) z
  have q : ⟪β₀ i,(x/2) • inverseRoot hn R₀ a⟫_ℝ =
      x/2*((ω₀ i)⁻¹ * ⟪β₀ i,a⟫_ℝ) := by
    refine (real_inner_smul_right (β₀ i) (inverseRoot hn R₀ a) (x/2)).trans ?_
    rw [← root_symm hn R₀,inverse_mode]
    exact congrArg (x/2*·) (real_inner_smul_left (β₀ i) a (ω₀ i)⁻¹)
  dsimp only [a] at q
  rw [score_apply,component_eq,e,q,LinearMap.adjoint_inner_right,real_inner_comm z,line]
  field_simp

theorem score_pair (hx : 0 < x) (y : Residual N) (i : Index N) :
    ⟪r.factor.symm y,r.factor.symm (line hn hm i)⟫_ℝ = 2 * score hn hm x i y := by
  obtain ⟨z,rfl⟩ := r.surj y
  rw [score_covariance hn hm hx,← r.square,r.factor.symm_apply_apply,
    factor_symm hn hm r,r.factor.apply_symm_apply]

theorem amplitude_smooth : ContDiff ℝ 1 r.amplitude := by
  let L := r.factor.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have c : ContDiff ℝ 1 (fun z => ‖L z‖^2) := L.contDiff.norm_sq (𝕜 := ℝ)
  exact contDiff_const.mul (c.neg.div_const 4).exp

theorem amplitude_score (hx : 0 < x) (y : Residual N) (i : Index N) :
    fderiv ℝ r.amplitude y (line hn hm i) = -score hn hm x i y * r.amplitude y := by
  let L := r.factor.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let a := √(r.jac * ((√(2*π))⁻¹ ^ Fintype.card (Haar.Free N × Fin 3)))
  have h := (((L.hasFDerivAt (x := y)).norm_sq.neg.mul_const ((4:ℝ)⁻¹)).exp.const_mul a)
  have e : r.amplitude = fun z => a * exp (-‖L z‖^2 * (4:ℝ)⁻¹) := by
    funext z
    rw [← div_eq_mul_inv]
    rfl
  simp only [Pi.neg_apply] at h
  rw [e,h.fderiv]
  have t : ⟪L y,L (line hn hm i)⟫_ℝ = _ := score_pair hn hm r hx y i
  simp [innerSL_apply_apply,t,two_mul]
  ring

end KSVacuum.Well
