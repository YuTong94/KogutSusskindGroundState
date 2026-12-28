import KSVacuum.DigitScale

/-!
# Scheduled preparation of the residual cell amplitudes

This compares a specific finite sampler with the exact binned Gaussian.
The denominator is polynomial. Evaluating or approximating its individual
normal probabilities in a gate model is a separate numerical problem.
-/

noncomputable section
open Finset
namespace KSVacuum.Initialization
open Physical.Ramp Cells

abbrev Record (N S : ℕ) := Label N → Fin (grid S+1)

variable {m N S : ℕ} {X : ℝ} (hn : 0 < N) (hm : 1 < m) (hX : 0 < X)
  (hS : 2 ≤ S) (hN : N ≤ S)

def prepared : EuclideanSpace ℂ (Record N S) :=
  let c := uniform (grid_pos hS)
  let h := scaled_covariance hn hm hX hS hN
  (c.joint h (roundedList hS) univ.toList).kept c.good

def binned : EuclideanSpace ℂ (Record N S) :=
  ((uniform (grid_pos hS)).rounded (covariance hn hm (initial X S))).amp

theorem prepared_norm : ‖prepared hn hm hX hS hN‖ ≤ 1 := Law.kept_norm _ _

theorem binned_norm : ‖binned (X := X) hn hm hS‖ = 1 := Law.amp_norm _

include hn hS hN in
theorem label_count : (Fintype.card (Label N) : ℝ) ≤ 6*(S:ℝ)^2 := by
  have e : Fintype.card (Label N) = 3*(N^2+1) := by
    rw [← dimension hn,finrank_euclideanSpace]
  rw [e]
  have k : N^2 ≤ S^2 := by gcongr
  have p : 1 ≤ S^2 := Nat.one_le_pow _ _ (by omega)
  exact_mod_cast (show 3*(N^2+1) ≤ 6*S^2 by omega)

set_option maxRecDepth 6000 in
theorem digitization :
    ‖prepared hn hm hX hS hN - binned (X := X) hn hm hS‖^2 ≤
      digitConstant (floorConstant m X) / (S:ℝ)^16 := by
  have hs : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have hp := zero_lt_one.trans_le hs
  have k := (uniform (grid_pos hS)).sample_vector (scaled_covariance hn hm hX hS hN)
    (roundedList hS) (by norm_num : (0:ℝ) < 1/8) (uniform_radius _)
    (by positivity) (list_precision hS)
  apply k.trans
  rw [grid,Nat.cast_pow]
  exact total_digit_cost (floor_pos hX m) hs (label_count hn hS hN)

set_option maxRecDepth 6000 in
theorem scheduled_digits (hc : digitConstant (floorConstant m X) ≤ (S:ℝ)^2) :
    ‖prepared hn hm hX hS hN - binned (X := X) hn hm hS‖ ≤ 1/(S:ℝ)^7 := by
  have hp : 0 < S := by omega
  apply le_of_sq_le_sq _ (by positivity)
  apply (digitization hn hm hX hS hN).trans
  apply (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ (S:ℝ)^16)).trans_eq
  field_simp

end KSVacuum.Initialization
