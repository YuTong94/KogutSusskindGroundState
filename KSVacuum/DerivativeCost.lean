import KSVacuum.ChartRoom

/-!
# Absorbing both first-derivative costs in a common tolerance
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

open Atlas MeasureTheory Set Metric Filter Topology
variable {d K C s t x : ℝ} {z : Residual N}

open Well
variable {hn : 0 < N} {hm : 1 < m}

variable (a : Room hn hm d K C s)
local notation "δ" => Well.delta C N s
local notation "χ" => Atlas.interior hn s
local notation "L₀" => Well.line hn hm

theorem line_bound (i : Oscillator.Index N) :
    ‖L₀ i‖ ≤ 8 * (N:ℝ)^2 := by
  have u := radius_estimate hn (L₀ i)
  change ‖L₀ i‖ ≤ _ * ‖(coordinates hn).symm (coordinates hn _)‖ at u
  rw [LinearEquiv.symm_apply_apply,Oscillator.basis_norm,mul_one] at u
  exact u

theorem mode_count (N : ℕ) : (Fintype.card (Oscillator.Index N) : ℝ) ≤ 8 * (N:ℝ)^2 := by
  exact_mod_cast Oscillator.dimension_upper N

include a

theorem Room.cost_sum {r : ℝ} {b : Oscillator.Index N → ℝ} (hb : ∀ i,
    |b i| ≤ 32*K*N^4/s * r) :
    s^4/2 * (∑ i, b i ^ 2) ≤ δ^2*r^2 := by
  have k := a.fixed.positive
  have hs := a.pos
  have u := sum_le_card_nsmul univ (fun i => b i ^ 2) ((32*K*N^4/s*r)^2) fun i _ =>
    (sq_abs (b i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hb i) 2)
  rw [card_univ,nsmul_eq_mul] at u
  have q := u.trans (mul_le_mul_of_nonneg_right (mode_count N) (sq_nonneg _))
  have t : 64*K*(N:ℝ)^5*s ≤ δ := by
    linarith only [a.cost 5 (by decide),show 0 ≤ K*(N:ℝ)^5*s by positivity]
  apply (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ s^4/2)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) t 2) (sq_nonneg r))
  exact le_of_eq (by field_simp; ring)

theorem Room.cut_cost (y : Residual N) :
    s^4/2 * (∑ i, (fderiv ℝ χ y (L₀ i))^2) ≤ δ^2 := by
  have h := a.fixed.positive
  have hs := a.pos
  rw [show δ^2 = δ^2 * (1:ℝ)^2 by simp]
  apply a.cost_sum
  intro i
  rw [← Real.norm_eq_abs,mul_one]
  apply (cut_bound hn a.fixed hs y (L₀ i)).trans
  apply (mul_le_mul_of_nonneg_left (line_bound i) (by positivity : 0 ≤ 4*K/s)).trans
  field_simp
  nlinarith [show (1:ℝ) ≤ N by exact_mod_cast hn]

theorem Room.jac_cost (hy : ‖z‖ ≤ d/2) :
    s^4/2 * (∑ i, (fderiv ℝ (weight d) z (L₀ i))^2) ≤ δ^2 * weight d z ^ 2 := by
  have k := a.fixed.positive
  have p := weight_pos d z
  have hs := a.pos
  apply a.cost_sum
  intro i
  rw [← Real.norm_eq_abs,mul_comm _ (weight d z)]
  apply (weight_bound hn a.fixed hy (L₀ i)).trans
  apply mul_le_mul_of_nonneg_left _ p.le
  apply (mul_le_mul_of_nonneg_left (line_bound i) (by positivity : 0 ≤ K*(N:ℝ)^2)).trans
  rw [le_div_iff₀ hs]
  apply (mul_le_of_le_one_right (by positivity) a.small).trans
  linarith only [show 0 ≤ K*(N:ℝ)^4 by positivity]

end KSVacuum.Physical.Slice
