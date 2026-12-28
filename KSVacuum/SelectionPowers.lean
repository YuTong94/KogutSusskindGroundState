import KSVacuum.SelectionWindow
import KSVacuum.Pulse

/-!
# Controlled times and energy amplitudes from the Hamiltonian alone
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection
open KSVacuum.Measurement.Fourier

set_option maxRecDepth 8000

open Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : E →L[ℂ] E} {x : E} {z : ℂ} {B e : ℝ} {S : ℕ}

omit [CompleteSpace E] in
theorem powers (h : H x = z • x) (k : ℕ) : (H ^ k) x = z ^ k • x := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ k ih =>
    rw [pow_succ,pow_succ]
    change (H^k) (H x) = _
    rw [h,map_smul,ih,smul_smul,mul_comm z]

theorem evolve (h : H x = z • x) : NormedSpace.exp H x = Complex.exp z • x := by
  let A := ContinuousLinearMap.apply ℂ E x
  have k := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) H).map A A.continuous
  have t := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const x
  rw [Complex.exp_eq_exp_ℂ]
  apply k.unique
  convert t using 1
  funext n
  change (n.factorial:ℂ)⁻¹ • ((H^n) x) = _
  rw [powers h,smul_smul]
  rfl

def duration (B : ℝ) (j : ℕ) := π*j/(2*B)

def controlled (B : ℝ) (j : ℕ) (H : E →L[ℂ] E) : E →L[ℂ] E :=
  turn ((j:ℝ)/4) • Simulation.pulse (-duration B j) H

theorem phase_action (hb : 0 < B) (h : H x = (e:ℂ) • x) (j : ℕ) :
    controlled B j H x = turn (j*Fourier.phase B e) • x := by
  have k : ((-Adiabatic.phase (-duration B j)) • H) x =
      (Complex.I * (↑(duration B j * e):ℂ)) • x := by
    change -Adiabatic.phase (-duration B j) • H x = _
    rw [h,smul_smul,Adiabatic.phase,Complex.ofReal_neg,
      mul_neg,neg_neg,mul_assoc,Complex.ofReal_mul]
  have t : j*Fourier.phase B e = j/4 + (j:ℝ)*e/(4*B) := by
    unfold Fourier.phase
    field_simp
    ring
  change turn ((j:ℝ)/4) • (Simulation.pulse (-duration B j) H x) = _
  rw [Simulation.pulse,evolve k,smul_smul,t,turn_add]
  rw [show duration B j * e = 2*π*((j:ℝ)*e/(4*B)) by unfold duration; ring]
  rfl

theorem time_bound (hb : 1 ≤ B) (hs : 1 ≤ S) :
    (∑ i ∈ range (bits B S), duration B (2^i)) < 1024*π*S := by
  have b := zero_lt_one.trans_le hb
  have h : ∑ i ∈ range (bits B S), (2:ℝ)^i = bins B S - (1:ℝ) := by
    simpa [bins,show (2:ℝ)-1=1 by norm_num] using geom_sum_mul (2:ℝ) (bits B S)
  simp only [duration,Nat.cast_pow,Nat.cast_ofNat,← sum_div,← mul_sum,h]
  rw [div_lt_iff₀ (by positivity)]
  have e := mul_lt_mul_of_pos_left (linear_window hb hs) pi_pos
  linarith only [e,pi_pos]

end KSVacuum.Measurement.Selection
