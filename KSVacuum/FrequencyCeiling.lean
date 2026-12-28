import KSVacuum.ReferenceSpectrum

/-!
# Polynomial energy ceilings for initialization

The curl is bounded using translations on the periodic cover. This also
controls the total zero point energy without counting individual Fourier
modes.
-/

noncomputable section
open Real Finset Module
open scoped Quaternion
namespace KSVacuum.Oscillator
open Hodge Axis

variable {N m : ℕ} (hn : 0 < N)

include hn in
theorem fwd_upper {f : Site → ℍ} (hp : Periodic N f) (i : Axis) :
    mass N (fwd i f) ≤ 4 * mass N f := by
  have h : Periodic N fun v => ‖f v‖^2 := fun v j => by simp only [hp v j]
  apply le_trans (siteSum_mono (g := fun v => 2 * ‖f (move v i 1)‖^2 + 2 * ‖f v‖^2)
    (fun v => ?_))
  · rw [siteSum_add,siteSum_mul,siteSum_mul,h.sum_move hn i 1,mass]
    ring_nf
    exact le_rfl
  · have e := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f (move v i 1)) (f v)) 2
    unfold fwd
    nlinarith [sq_nonneg (‖f (move v i 1)‖ - ‖f v‖)]

include hn in
theorem curl_upper {A : Links} (hp : Periodic N A) (ho : Orthogonal N A) :
    mass N (curl A) ≤ 8 * totalMass N A := by
  rw [← orthogonal_energy hn hp ho,gradientEnergy,gradientEnergy,totalMass]
  have e i j := fwd_upper hn (periodic_component hp i) j
  linarith [e x x,e x y,e y x,e y y]

theorem dimension_upper (N : ℕ) : Fintype.card (Index N) ≤ 8*N^2 := by
  unfold Index
  rw [Fintype.card_fin]
  apply (transverse N).finrank_le.trans
  rw [(WithLp.linearEquiv 2 ℝ (Axis × Sites N → ℍ)).finrank_eq,Module.finrank_pi_fintype]
  simp only [Quaternion.finrank_eq_four,sum_const,card_univ,smul_eq_mul,Fintype.card_prod,
    show Fintype.card Axis = 2 by decide,Sites,Fintype.card_fin]
  exact le_of_eq (by ring)

theorem freq_upper (m : ℕ) (hm : 1 < m) {α : ℝ} (ha : 0 ≤ α) (hu : α ≤ 1)
    (i : Index N) :
    freq hn (Plan.manuscript m hm N).2 α i ≤ (3+6*(m:ℝ)) * N := by
  let r := (Plan.manuscript m hm N).2
  let A := fieldMode hn r α i
  have hp : Periodic N A := field_periodic hn _
  have h₁ : totalMass N A = 1 := mode_norm hn r α i
  have h₂ := curl_upper hn hp (field_orthogonal hn _)
  have h₃ : pinMass r A ≤ 32*(m:ℝ) * totalMass N A := by
    rw [pinMass,totalMass,mul_add]
    exact add_le_add (Linear.B_uniform m hm hn hp x) (Linear.B_uniform m hm hn hp y)
  rw [h₁] at h₂ h₃
  apply le_of_sq_le_sq _ (by positivity)
  rw [freq_sq hn _ ha, stiffness]
  have h₄ : α * pinMass r A ≤ 32*(m:ℝ) :=
    (mul_le_of_le_one_left (pinMass_nonneg _ _) hu).trans (by simpa using h₃)
  have h₅ : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h₆ : 1 ≤ (N:ℝ)^2 := one_le_pow₀ h₅
  change (N:ℝ)^2 * mass N (curl A) + α * pinMass r A ≤ _
  have h₇ := mul_le_mul_of_nonneg_left (by nlinarith : (8:ℝ)+32*m ≤ (3+6*(m:ℝ))^2)
    (sq_nonneg (N:ℝ))
  nlinarith only [h₇,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (N:ℝ)),h₄,
    mul_le_mul_of_nonneg_left h₆ (show (0:ℝ) ≤ 32*m by positivity)]

theorem vacuum_ceiling (m : ℕ) (hm : 1 < m) :
    vacuumEnergy hn (Plan.manuscript m hm N).2 1 ≤ (12+24*(m:ℝ))*N^3 := by
  have h := sum_le_sum (s := univ) fun i _ => freq_upper hn m hm zero_le_one le_rfl i
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  have hd : (Fintype.card (Index N):ℝ) ≤ 8*(N:ℝ)^2 := by exact_mod_cast dimension_upper N
  unfold vacuumEnergy
  linarith only [h,mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ (3+6*(m:ℝ))*N)]

end KSVacuum.Oscillator
