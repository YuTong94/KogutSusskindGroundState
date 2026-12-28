import KSVacuum.SearchSchedule

/-!
# Checking the single-well scale at the prescribed starting coupling

The estimates are simultaneous in all N ≤ S for each fixed choice
of reduction ratio and chart constant. The energy comparison leaves
enough precision for the initialization and a spin projection.
-/

noncomputable section
open Filter
set_option maxRecDepth 6000
namespace KSVacuum.Physical.Ramp

variable {X C : ℝ} {m S N : ℕ}

theorem starting_radius (hX : 0 < X) (hS : 2 ≤ S) :
    Well.radius (initial X S) ≤ 1/(S:ℝ)^32 := by
  have hs : 0 < (S:ℝ) := by exact_mod_cast (show 0 < S by omega)
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [Well.radius_pow (initial_range hX hS).1,div_pow,one_pow,← pow_mul,initial]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)

def seedError (S : ℕ) := 1/(S:ℝ)^9

theorem well_scale (hX : 0 < X) (hC : 30000 ≤ C) (m : ℕ) :
    ∀ᶠ S : ℕ in atTop, ∀ N ≤ S,
      Well.Fits C m N (Well.radius (initial X S)) ∧
      40/7 * Well.tolerance C m N (Well.radius (initial X S)) ≤ seedError S ^ 2 := by
  let a := 100*C*(32+64*(m:ℝ))
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop a)] with S hS ha
  intro N hN
  have hc : 0 < C := by linarith
  have hn : (N:ℝ) ≤ S := by exact_mod_cast hN
  have t : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have ht := zero_lt_one.trans_le t
  have r := (Well.radius_pos (initial_range hX hS).1).le
  have u : a * (N:ℝ)^12 * Well.radius (initial X S) ≤ seedError S ^ 2 := by
    calc
      _ ≤ (S:ℝ)^2 * (S:ℝ)^12 * (1/(S:ℝ)^32) := by
        have b := ha.trans (le_self_pow₀ t (by decide : 2 ≠ 0))
        exact mul_le_mul (mul_le_mul b (pow_le_pow_left₀ (by positivity) hn _)
          (by positivity) (by positivity)) (starting_radius hX hS) r (by positivity)
      _ = _ := by rw [seedError]; field_simp
  have e : seedError S ≤ 1 := div_le_self zero_le_one (one_le_pow₀ t)
  refine ⟨u.trans (pow_le_one₀ (by unfold seedError; positivity) e),?_⟩
  unfold Well.tolerance
  unfold a at u
  linarith only [u,sq_nonneg (seedError S)]

theorem well_tail (hX : 0 < X) (m : ℕ) :
    ∀ᶠ S : ℕ in atTop, ∀ N ≤ S,
      Well.height m N ≤ initial X S / 2 * ((twiceSpin S:ℝ)/2)^2 * (seedError S)^2 := by
  let k := X/(1+X)/2
  have hk : 0 < k := by unfold k; positivity
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((32+64*(m:ℝ))/k))] with S hS ha
  intro N hN
  have t : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have ht := zero_lt_one.trans_le t
  calc
    _ ≤ k*S*(S:ℝ)^3 := mul_le_mul ((div_le_iff₀' hk).mp ha)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hN) _) (by positivity) (by positivity)
    _ = k*(S:ℝ)^4 := by ring
    _ ≤ k*(S:ℝ)^326 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t (by decide)) hk.le
    _ = _ := by
      rw [div_mul_eq_mul_div (initial X S),electric_power X hS,seedError]
      unfold k
      field_simp

end KSVacuum.Physical.Ramp
