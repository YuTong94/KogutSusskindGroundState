import KSVacuum.RampOperators

/-!
# A lower bound on B₁ in the proposed schedule

At the midpoint of the first affine ramp, the change in the kinetic
coefficient gives a contribution of order J² to the operator speed.
The derivative of the potential can remove at most a term of order N⁴.
-/

noncomputable section
namespace KSVacuum.Physical.Ramp
open Poly

variable {N m n : ℕ} (hn : 0 < N) (hN : 2 ≤ N) (hm : 1 < m) {a X : ℝ}

theorem mid_scalar (ha : 0 ≤ a) (h : a ≤ X/2) (hX : 0 < X) :
    (X-a)/affine a X (1/2)^2 ≤ 4/X := by
  have e : X/2 ≤ affine a X (1/2) := by unfold affine; linarith
  have p := (half_pos hX).trans_le e
  rw [div_le_div_iff₀ (by positivity) hX]
  nlinarith [pow_le_pow_left₀ (half_pos hX).le e 2]

include hN in
theorem mid_speed (ha : 0 ≤ a) (h : a ≤ X/2) (hX : 0 < X) (k : 1 ≤ n) :
    X/4 * Test.weight n - 4/X * (8*(N:ℝ)^4+16) ≤
      ‖velocity (embed hn .physical n) hm a X (1/2)‖ := by
  let U := embed hn .physical n
  have p : 0 ≤ X-a := by linarith
  apply le_trans _ (norm_sub_norm_le (((X-a)/2) • electricOp U)
    (((X-a)/affine a X (1/2)^2) • raw U hm 1))
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  apply sub_le_sub
  · exact mul_le_mul (by linarith) (electric_floor hn hN k) (weight_nonneg _) (by positivity)
  · exact mul_le_mul (mid_scalar ha h hX) (raw_bound U hm zero_le_one le_rfl)
      (norm_nonneg _) (by positivity)

def initial (X : ℝ) (S : ℕ) := (X/(1+X)) / (S:ℝ)^128

def twiceSpin (S : ℕ) := 2*S^236

theorem initial_range {S : ℕ} (hX : 0 < X) (hS : 2 ≤ S) :
    0 < initial X S ∧ initial X S ≤ X/2 := by
  have s : 2 ≤ (S:ℝ) := by exact_mod_cast hS
  unfold initial
  refine ⟨by positivity,div_le_div₀ hX.le ?_ (by norm_num) ?_⟩
  · exact div_le_self hX.le (by linarith)
  · exact s.trans (le_self_pow₀ (by linarith) (by decide))

theorem cutoff_weight (S : ℕ) :
    (S:ℝ)^472 ≤ Test.weight (twiceSpin S) := by
  have e : ((twiceSpin S:ℕ):ℝ) = 2*(S:ℝ)^236 := by unfold twiceSpin; push_cast; rfl
  rw [Test.weight,e,show 472 = 236 * 2 by decide,pow_mul]
  have h : 0 ≤ (S:ℝ)^236 := by positivity
  generalize (S:ℝ)^236 = y at *
  nlinarith

theorem velocity_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U : E →ₗᵢ[ℂ] States hn .physical) {t : ℝ}
    (h : 0 < affine a X t) :
    deriv (fun r => H U hm (affine a X r) 1) t =
      velocity U hm a X t :=
  (first_deriv _ _ h).deriv

def scheduled (hn : 0 < N) (hm : 1 < m) (X : ℝ) (S : ℕ) :=
  fun t => H (embed hn .physical (twiceSpin S)) hm (affine (initial X S) X t) 1

include hN in
set_option maxRecDepth 4000 in
theorem scheduled_lower (hX : 0 < X) {S : ℕ} (hS : N ≤ S) :
    X/4 * (S:ℝ)^472 - 4/X * (8*(N:ℝ)^4+16) ≤
      ‖deriv (scheduled hn hm X S) (1/2)‖ := by
  obtain ⟨ha,h⟩ := initial_range hX (hN.trans hS)
  have k : 1 ≤ twiceSpin S := Nat.one_le_iff_ne_zero.mpr (by
    have : 0 < S := by omega
    unfold twiceSpin
    positivity)
  have hp : 0 < affine (initial X S) X (1/2) := by unfold affine; linarith
  have eq : deriv (scheduled hn hm X S) (1/2) = velocity (embed hn .physical (twiceSpin S)) hm (initial X S) X (1/2) :=
    velocity_eq hn hm _ hp
  rw [eq]
  exact (sub_le_sub (mul_le_mul_of_nonneg_left (cutoff_weight S) (by positivity : 0 ≤ X/4))
    le_rfl).trans (mid_speed hn hN hm ha.le h hX k)

end KSVacuum.Physical.Ramp
