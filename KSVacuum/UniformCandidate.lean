import KSVacuum.CandidateAccuracy

/-!
# Uniform accuracy for a good candidate, §7.4

Only the path gap and the input and synthesis specifications enter.
All estimates are uniform over allowed lattice sizes N ≤ S.
-/

noncomputable section
open Filter
namespace KSVacuum.Simulation
open Physical Physical.Poly Physical.Ramp Quadrature
set_option maxRecDepth 8000

variable {N m S : ℕ} {hm : 1 < m} {X C g : ℝ}

def cost (X g C : ℝ) := C+1+2*stepConstant X+fullConstant X (g/2)

theorem cost_pos (hX : 0 < X) (hg : 0 < g) (hC : 0 ≤ C) : 0 < cost X g C := by
  unfold cost stepConstant fullConstant overhead Adiabatic.cost accelerationCoeff
  unfold speedCoeff D
  positivity

theorem loss_le (hX : 0 < X) (hg : 0 < g) (hS : 2 ≤ S) :
    loss X g (C/(S:ℝ)^5) S ≤ cost X g C/(S:ℝ)^5 := by
  have t : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have p := zero_lt_one.trans_le t
  have r : (S:ℝ)^5 ≤ (S:ℝ)^40 := pow_le_pow_right₀ t (by decide)
  have a := div_le_div_of_nonneg_left (by unfold stepConstant speedCoeff D; positivity :
    0 ≤ stepConstant X) (by positivity) r
  have t' : (S:ℝ)^5 ≤ (S:ℝ)^52 := pow_le_pow_right₀ t (by decide)
  have b := div_le_div_of_nonneg_left (fullConstant_nonneg hX (half_pos hg)) (by positivity) t'
  rw [loss,totalLoss,tolerance,cost,add_div,add_div,add_div,mul_div_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left a (by norm_num))) b

theorem candidate_eventually (hX : 0 < X) (p : PathBound hm X g) (hC : 0 ≤ C) :
    ∀ᶠ S : ℕ in atTop, ∀ N ≤ S, ∀ s : Size N,
      0 < cost X g C ∧ Nonempty (Candidate s.pos hm X S) ∧
      success s hm X S (C/(S:ℝ)^5) (1-2*cost X g C/(S:ℝ)^5) ((1+4*cost X g C)/(S:ℝ)^5) := by
  filter_upwards [cutoff_ready hX g,eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (34816*D X)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (cost X g C))] with S hJ hS hb hk
  intro N hn s
  have t : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have hp := zero_lt_one.trans_le t
  have hc := hb.trans (le_self_pow₀ t (by decide : 4 ≠ 0))
  have hl := loss_le (C := C) hX p.positive hS
  have h := hl.trans_lt ((div_lt_one (by positivity)).mpr
    (hk.trans_le (le_self_pow₀ t (by decide : 5 ≠ 0))))
  refine ⟨cost_pos hX p.positive hC,⟨Candidate.exactLists s.pos hm hX hS hn hc⟩,
    success_mono (s := s) (candidate_accuracy s hX p hS hn (hJ _ hn) h) ?_ ?_⟩
  · rw [mul_div_assoc]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hl (by norm_num)) _
  · rw [add_div,mul_div_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by norm_num))

end KSVacuum.Simulation
