import KSVacuum.SampledModes

/-!
# The discrete ground exponent differs from the free one by a bounded amount
-/

noncomputable section
open Real Finset
namespace KSVacuum.Oscillator.Mesh
open Hodge LinearMap
open scoped InnerProductSpace

variable {N M m : ℕ} (hn : 0 < N) (r : Plan N M)
  {δ α x y : ℝ}

def energy (δ α : ℝ) := (∑ i, rate hn r δ α i)/2

theorem energy_ge (hd : 0 < δ) (ha : 0 ≤ α) :
    vacuumEnergy hn r 0 ≤ energy hn r δ α := by
  rw [vacuumEnergy,energy,← trace_freq (basis hn r 0) (modes hn r δ α)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by norm_num)
  exact le_of_sq_le_sq ((rms hn r le_rfl (mode_norm hn r δ α i)).trans
    (stiff_le hn r hd ha i)) (rate_nonneg hn r hd ha i)

theorem trial_form (hd : 0 < δ) (hu : α ≤ 1) (i : Index N) :
    ⟪basis hn r 0 i, step hn r δ α (basis hn r 0 i)⟫_ℝ ≤
      cosh (δ*(freq hn r 0 i + pinMass r (fieldMode hn r 0 i)/2 +
      if freq hn r 0 i < 1 then 1 else 0)) := by
  have e (v : Space N) (t : ℝ) :
      pinMass r (field hn (t • v)) = t^2 * pinMass r (field hn v) := by
    simp only [pinMass,map_smul,Linear.B_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_add]
  rw [step_form,free,spread,scale_mode,scale_mode,real_inner_smul_right,
    real_inner_self_eq_norm_sq,basis_norm,one_pow,mul_one,e,
    sq_sqrt (zero_le_one.trans (ratio_ge (length_ge hn r hd i)))]
  exact trial_bound hd (freq_nonneg hn r 0 i) (pinMass_nonneg _ _) hu

theorem average_le (hd : 0 < δ) (ha : 0 ≤ α) (hu : α ≤ 1) (i : Index N) :
    averageFreq (modes hn r δ α) (rate hn r δ α) (basis hn r 0 i) ≤
      freq hn r 0 i + pinMass r (fieldMode hn r 0 i)/2 +
        if freq hn r 0 i < 1 then 1 else 0 := by
  let B := freq hn r 0 i + pinMass r (fieldMode hn r 0 i)/2 +
    if freq hn r 0 i < 1 then 1 else 0
  have hB : 0 ≤ B := add_nonneg
    (add_nonneg (freq_nonneg _ _ _ _) (by exact div_nonneg (pinMass_nonneg _ _) (by norm_num)))
      (by split <;> norm_num)
  have h := trial_form hn r hd hu i
  rw [mode_form _ _ (step_symm hn r δ α) (mode_eigen hn r hd ha)] at h
  have a := cosh_average _ (fun j => δ*rate hn r δ α j) (basis_norm hn r 0 i) h
  simp only [mul_pow,mul_assoc,← Finset.mul_sum] at a
  apply le_of_sq_le_sq _ hB
  apply (rms_bound _ _ (basis_norm hn r 0 i)).trans
  exact le_of_mul_le_mul_left a (sq_pos_of_pos hd)

theorem energy_le (hm : 1 < m) (hd : 0 < δ) (ha : 0 ≤ α) (hu : α ≤ 1) :
    let p := (Plan.manuscript m hm N).2
    energy hn p δ α ≤ vacuumEnergy hn p 0 + groundCost m := by
  intro p
  have e := sum_le_sum (s := univ) (fun i _ => average_le hn p hd ha hu i)
  rw [trace_freq, sum_add_distrib, sum_add_distrib, ← sum_div] at e
  have k : (∑ j, pinMass p (fieldMode hn p 0 j)) ≤ 256*(m:ℝ) :=
    pin_trace m hm hn (basis hn p 0).orthonormal
  unfold energy vacuumEnergy groundCost
  linarith only [e,k,few_low hn p le_rfl]

end KSVacuum.Oscillator.Mesh
