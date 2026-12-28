import KSVacuum.EndpointAccuracy

/-!
# Explicit bit and lattice dependence of the endpoint cutoff

For fixed coupling and gap, one constant offset works for every
size and precision, and also for every larger common cutoff.
-/

noncomputable section
namespace KSVacuum.Physical.Poly
open Haar

variable {N m n k p c : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector} {x a b g ε : ℝ}
  {h : TwoLevels (States hn j) a b}

def extra (N p c : ℕ) := c + 4*(Nat.log 2 N + 1) + 2*p

def Offset (x g : ℝ) (c : ℕ) := 1 ≤ c ∧ 16/x * (1/2:ℝ)^c ≤ g/64

theorem offset_exists (hx : 0 < x) (hg : 0 < g) : ∃ c, Offset x g c := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < (g/64)/(16/x) by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨k+1,by omega,?_⟩
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < 16/x)]
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (Nat.le_succ k)).trans hk.le

theorem log_absorb (N : ℕ) : (N:ℝ)^4 * (1/2:ℝ)^(4*(Nat.log 2 N + 1)) ≤ 1 := by
  have e : (N:ℝ) ≤ (2:ℝ)^(Nat.log 2 N + 1) :=
    by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  rw [Nat.mul_comm,pow_mul,← mul_pow,div_pow,one_pow,← mul_div_assoc,mul_one]
  exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr e)

theorem bits_suffice (hx : 0 < x) (hc : Offset x g c) (he : (1/2:ℝ)^p ≤ ε)
    (hk : extra N p c ≤ k) : excess N x k ≤ g*(ε/8)^2 := by
  have hp : 0 < ε := lt_of_lt_of_le (by positivity) he
  have hq : 0 ≤ g/64 := le_trans (by positivity) hc.2
  calc
    _ ≤ 2 * B N x * (1/2:ℝ)^(extra N p c) := by
      unfold excess B
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by positivity)
    _ = 16/x * (1/2:ℝ)^c * ((N:ℝ)^4 * (1/2:ℝ)^(4*(Nat.log 2 N+1))) * ((1/2:ℝ)^p)^2 := by
      rw [extra,pow_add,pow_add,Nat.mul_comm 2 p,pow_mul,B]
      ring
    _ ≤ g/64 * 1 * ε^2 := by
      gcongr
      · exact hc.2
      · exact log_absorb _
    _ = _ := by ring

theorem logarithmic_cutoff (hN : 2 ≤ N) (hx : 0 < x) (e : h.form = form hn hm j x 0)
    (hg : 0 < g) (hl : g ≤ b-a) (hc : Offset x g c) (he : (1/2:ℝ)^p ≤ ε) (he' : ε ≤ 1)
    (hk : start N x + extra N p c ≤ n) :
    EndpointResult hm x a g ε h.ground n := by
  have h₁ : 1 ≤ extra N p c := by unfold extra; omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show start N x ≤ n by omega)
  exact endpoint_accuracy hN hx e hg hl (lt_of_lt_of_le (by positivity) he) he'
    (by omega) (bits_suffice hx hc he (by omega))

end KSVacuum.Physical.Poly
