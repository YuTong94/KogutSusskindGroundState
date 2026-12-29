import KSVacuum.MicroHeatNearAsymptotic

/-!
# Sharp comparison of the leading free Gaussian and the exact heat kernel
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

def flatRadial (t θ : ℝ) := 2*heatScale t * exp (-2*θ^2/t)

def flatRatio (t : ℝ) (p q : GroupQ) :=
  flatRadial t (geodesic p q/2) / oneLink t p q

variable {t θ : ℝ} (ht : 0 < t) (hu : t ≤ 1/32)
include ht hu

theorem radial_small_open (e : 0 < θ) (h : θ ≤ π/2) :
    (1-16*t)*flatRadial t θ ≤ radialKernel t θ ∧
      sinc θ * radialKernel t θ ≤ exp (t/8)*flatRadial t θ := by
  have u : t ≤ 1 := by linarith
  have y := sin_pos_of_pos_of_lt_pi e (by linarith [pi_pos])
  have w : 0 ≤ 1-16*t := by linarith
  have a := heatScale_pos ht
  have h₀ : 2*heatScale t ≤ amplitude t := by
    rw [amplitude_scale ht,mul_right_comm]
    exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
  constructor
  · apply le_of_mul_le_mul_left _ y
    rw [image_identity ht]
    apply le_trans _ (mul_le_mul_of_nonneg_left (image_small ht u e h) (amplitude_pos ht).le)
    rw [flatRadial,oddGaussian]
    exact (mul_le_mul (sin_le e.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le) w)
      (by positivity) e.le).trans_eq (by ring)
  rw [sinc_of_ne_zero e.ne',div_mul_eq_mul_div,div_le_iff₀ e,image_identity ht]
  refine (mul_le_mul_of_nonneg_left (image_near ht u e h).2 (amplitude_pos ht).le).trans_eq ?_
  rw [amplitude_scale ht,flatRadial,oddGaussian]
  ring

theorem radial_small (h : θ ∈ Set.Icc (0:ℝ) (π/2)) :
    (1-16*t)*flatRadial t θ ≤ radialKernel t θ ∧
      sinc θ * radialKernel t θ ≤ exp (t/8)*flatRadial t θ := by
  rw [← closure_Ioo (half_pos pi_pos).ne] at h
  have c := radialKernel_continuous ht
  have d : Continuous (flatRadial t) := by unfold flatRadial; fun_prop
  exact closure_minimal (s := Set.Ioo (0:ℝ) (π/2))
    (t := {u | (1-16*t)*flatRadial t u ≤ radialKernel t u} ∩
      {u | sinc u * radialKernel t u ≤ exp (t/8)*flatRadial t u})
    (fun _ m => radial_small_open ht hu m.1 m.2.le)
    ((isClosed_le (continuous_const.mul d) c).inter
      (isClosed_le (continuous_sinc.mul c) (continuous_const.mul d))) h

theorem flatRatio_bounds {p q : GroupQ} (h : geodesic p q ≤ π) :
    exp (-(t/8)) * sinc (geodesic p q/2) ≤ flatRatio t p q ∧
      flatRatio t p q ≤ 1/(1-16*t) := by
  obtain ⟨a,b⟩ := radial_small ht hu
    (show geodesic p q/2 ∈ Set.Icc (0:ℝ) (π/2) from
      ⟨div_nonneg (geodesic_bounds p q).1 zero_le_two,div_le_div_of_nonneg_right h zero_le_two⟩)
  have y : radialKernel t (geodesic p q/2) = oneLink t p q := by
    rw [geodesic,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rfl
  rw [y] at a b
  unfold flatRatio
  have d := oneLink_pos ht (by linarith) p q
  constructor
  · rw [le_div_iff₀ d,exp_neg,mul_assoc,inv_mul_le_iff₀ (exp_pos _)]
    exact b
  rw [div_le_div_iff₀ d (by linarith),one_mul,mul_comm]
  exact a

end KSVacuum.Physical.PW.Micro
