import KSVacuum.LogAverage

/-!
# Exponential independence of period and twist per temporal cell

A proportional truncation order balances the spectral tail with growth
of the Fourier row bound, without an inverse on the infinite lattice.
-/

noncomputable section
open Finset Real Filter Topology
namespace KSVacuum.CircleLog
open Uneven.Slab

variable {T U n : ℕ} {α b c a M s t : ℝ} {f g : ℝ → ℂ}
variable {I : Type} [Fintype I] [DecidableEq I]
variable {R S : ℝ → Matrix I I ℂ} {A : Matrix I I ℂ}

def rate (α M a : ℝ) := (1-a)*α/(2*M)
def constant (a : ℝ) := 2/(1-a)+4

theorem rate_pos (ha : 0 < α) (hm : 2 ≤ M) (l : a < 1) : 0 < rate α M a := by
  have h : 0 < 1-a := by linarith
  have m : 0 < M := by linarith
  unfold rate
  positivity

theorem constant_pos (l : a < 1) : 0 < constant a := by
  have h : 0 < 1-a := by linarith
  unfold constant
  positivity

theorem truncate (ha : 0 < α) (hm : 2 ≤ M) (e : 0 ≤ a) (l : a < 1)
    (s : ℝ) (hs : 0 ≤ s) :
    ∃ n : ℕ, a^(n+1) ≤ exp (-rate α M a*s) ∧
      exp (-α*s)*M^n ≤ exp (-rate α M a*s) := by
  have h : 0 < M := by linarith
  let x := α*s/(2*M)
  have hx : 0 ≤ x := by unfold x; positivity
  let n := ⌊x⌋₊
  have hn : (n:ℝ) ≤ x := Nat.floor_le hx
  have ht : x < n+1 := Nat.lt_floor_add_one x
  have v : -rate α M a * s = x*(a-1) := by unfold x rate; ring
  refine ⟨n,?_,?_⟩
  · have y : a ≤ exp (a-1) := by linarith [add_one_le_exp (a-1)]
    apply (pow_le_pow_left₀ e y (n+1)).trans
    rw [← exp_natCast_mul,v,Nat.cast_succ,exp_le_exp]
    exact mul_le_mul_of_nonpos_right ht.le (by linarith)
  have y : M ≤ exp M := by linarith [add_one_le_exp M]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le y n) (exp_pos _).le).trans
  rw [← exp_natCast_mul,← exp_add,v,exp_le_exp]
  have z : x*(2*M) = α*s := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hn h.le,mul_nonneg hx e,
    mul_le_mul_of_nonneg_left hm hx]

theorem Regular.exponential (h : Regular R α M a) (r : 0 < T) (q : 0 < U) (s t : ℝ) :
    ‖mean T s (ld ∘ R) - mean U t (ld ∘ R)‖ ≤
      Fintype.card I * constant a * exp (-rate α M a*(min T U:ℕ)) := by
  obtain ⟨n,u,v⟩ := truncate h.decay h.budget h.pos h.gap (min T U:ℕ) (by positivity)
  apply (h.compare r q s t n).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold constant
  rw [add_mul,div_mul_eq_mul_div,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right u (sub_nonneg.mpr h.gap.le)) (by norm_num))
    (mul_le_mul_of_nonneg_left v (by norm_num))

end KSVacuum.CircleLog
