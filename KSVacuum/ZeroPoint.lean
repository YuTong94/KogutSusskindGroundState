import KSVacuum.NormalModes
import KSVacuum.PinRows

/-!
# A uniform upper and lower bound for the oscillator ground energy

Use the pinned normal basis to test the free frequencies for the lower
bound, and the free normal basis in the opposite direction for the upper
bound. All modes below frequency one together cost a bounded amount.
-/

noncomputable section
open Real Finset
namespace KSVacuum.Oscillator
open Hodge
variable {N M : ℕ} (hn : 0 < N) (r : Plan N M)

def vacuumEnergy (α : ℝ) := (∑ i, freq hn r α i)/2

theorem rms {α : ℝ} (ha : 0 ≤ α) {v : Space N} (hv : ‖v‖ = 1) :
    averageFreq (basis hn r α) (freq hn r α) v ^ 2 ≤ stiffness r α (field hn v) :=
  (rms_bound _ _ hv).trans_eq (diagonal hn r ha v).symm

theorem energy_mono {α β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) :
    vacuumEnergy hn r α ≤ vacuumEnergy hn r β := by
  unfold vacuumEnergy
  rw [← trace_freq (basis hn r α) (basis hn r β)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun i _ => ?_
  apply le_of_sq_le_sq _ (freq_nonneg hn r β i)
  apply (rms hn r ha (basis_norm hn r β i)).trans
  rw [freq_sq hn r (ha.trans hab),stiffness,stiffness]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hab (pinMass_nonneg _ _))

theorem few_low {α : ℝ} (ha : 0 ≤ α) :
    (∑ i, if freq hn r α i < 1 then (1:ℝ) else 0) ≤ 512 := by
  have e := (normal hn r ha).shell_size hn 0
  have k (i : Index N) : ⌊freq hn r α i⌋₊ = 0 ↔ freq hn r α i < 1 :=
    Nat.floor_eq_zero
  simp_rw [k] at e
  norm_num at e
  rw [← sum_filter, sum_const,nsmul_eq_mul, mul_one]
  exact_mod_cast e

theorem energy_trial {α : ℝ} (ha : 0 ≤ α) (hu : α ≤ 1) (i : Index N) :
    averageFreq (basis hn r α) (freq hn r α) (basis hn r 0 i) ≤
      freq hn r 0 i + pinMass r (fieldMode hn r 0 i)/2 +
      if freq hn r 0 i < 1 then 1 else 0 := by
  apply shifted_rms (freq_nonneg hn r 0 i) (pinMass_nonneg _ _)
  apply (rms hn r ha (basis_norm hn r 0 i)).trans
  rw [freq_sq hn r le_rfl,stiffness,stiffness,zero_mul,add_zero]
  exact add_le_add le_rfl (mul_le_of_le_one_left (pinMass_nonneg _ _) hu)

def groundCost (m : ℕ) : ℝ := 256 + 64*m

theorem energy_bounds (m : ℕ) (hm : 1 < m) {α : ℝ} (ha : 0 ≤ α) (hu : α ≤ 1) :
    let p := (Plan.manuscript m hm N).2
    vacuumEnergy hn p α ∈ Set.Icc (vacuumEnergy hn p 0)
      (vacuumEnergy hn p 0 + groundCost m) := by
  let p := (Plan.manuscript m hm N).2
  refine ⟨energy_mono hn p le_rfl ha, ?_⟩
  have e := sum_le_sum (s := univ) (fun i _ => energy_trial hn p ha hu i)
  rw [trace_freq, sum_add_distrib, sum_add_distrib, ← sum_div] at e
  have k : (∑ j, pinMass p (fieldMode hn p 0 j)) ≤ 256*(m:ℝ) :=
    pin_trace m hm hn (basis hn p 0).orthonormal
  change (∑ i, freq hn p α i)/2 ≤ (∑ i, freq hn p 0 i)/2 + (256 + 64*(m:ℝ))
  linarith only [e,k,few_low hn p le_rfl]

end KSVacuum.Oscillator
