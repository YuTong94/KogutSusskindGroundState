import KSVacuum.BranchError
import KSVacuum.PreparationSchedule

/-!
# Power-of-two candidates and precision for ranking

The set, number of median rounds and tolerated error do not depend
on which fixed power of two admits the analytic gap argument.
-/

noncomputable section
open Filter
namespace KSVacuum.Simulation
open Measurement

abbrev Choice (S : ℕ) := Fin (Nat.log 2 S)
def ratio {S : ℕ} (j : Choice S) := 2^(j.val+1)

variable {S m n : ℕ} {x : ℝ}

theorem ratio_range (i : Choice S) : 1 < ratio i ∧ ratio i ≤ S := by
  have h : 0 < S := lt_of_lt_of_le (Nat.zero_lt_of_lt i.isLt) (Nat.log_le_self _ _)
  exact ⟨one_lt_pow₀ (by decide) (Nat.succ_ne_zero _),
    (Nat.le_log_iff_pow_le (by decide : 1 < (2:ℕ)) h.ne').mp i.isLt⟩

theorem ratio_present (h : 2^(n+1) ≤ S) : ∃ i : Choice S, ratio i = 2^(n+1) :=
  ⟨⟨n,Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) h⟩,rfl⟩

theorem ratio_eventually (hm : 1 < m) (h : ∃ n : ℕ, m = 2^n) :
    ∀ᶠ S : ℕ in atTop, ∃ i : Choice S, ratio i = m := by
  obtain ⟨n,rfl⟩ := h
  cases n with
  | zero => simp at hm
  | succ n => exact (eventually_ge_atTop _).mono fun _ h => ratio_present h

def searchBits (S : ℕ) := (Nat.log 2 S + 1)*12
def mistake (S : ℕ) := 1/(S:ℝ)^12
def perturb (S : ℕ) := 1/(S:ℝ)^10

theorem bits_bound (h : 2 ≤ S) : (1/2:ℝ)^searchBits S ≤ mistake S := by
  have hp : 0 < (S:ℝ) := by exact_mod_cast (show 0 < S by omega)
  have e : (S:ℝ) ≤ 2^(Nat.log 2 S+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) S).le
  rw [div_pow,one_pow,searchBits,pow_mul,mistake]
  gcongr

theorem mistake_le (h : 2 ≤ S) : mistake S ≤ 1 := by
  have t : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  exact div_le_self zero_le_one (one_le_pow₀ t)

theorem search_budget (h : 10 ≤ S) :
    9/10 ≤ 91/100*(1-mistake S/100)-4*perturb S-
      Fintype.card (Choice S)*(mistake S/100+4*perturb S) := by
  have a : (10:ℝ) ≤ S := by exact_mod_cast h
  have b : 1 ≤ (S:ℝ) := by linarith
  have t : 0 < (S:ℝ) := by linarith
  have e : (Fintype.card (Choice S):ℝ) ≤ S := by
    rw [Fintype.card_fin]
    exact_mod_cast Nat.log_le_self _ _
  have h₁ : 4*perturb S ≤ 1/(1000*(S:ℝ)) := by
    rw [perturb,← mul_div_assoc,mul_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ (S:ℝ) 9]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show (4000:ℝ) ≤ (S:ℝ)^9 from le_trans (by norm_num : (4000:ℝ) ≤ 10^9)
        (pow_le_pow_left₀ (by norm_num) a _)) t.le]
  have h₂ : mistake S/100 ≤ 1/(1000*(S:ℝ)) := by
    rw [mistake]
    field_simp
    have k := (le_self_pow₀ b (by decide : 11 ≠ 0))
    linarith
  have hs : 1/(1000*(S:ℝ)) ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have l := mul_le_mul e (add_le_add h₂ h₁) (by unfold mistake perturb; positivity) t.le
  rw [show (S:ℝ)*(1/(1000*S)+1/(1000*S)) = 2/1000 by field_simp; ring] at l
  linarith only [h₁,h₂,hs,l]

end KSVacuum.Simulation
