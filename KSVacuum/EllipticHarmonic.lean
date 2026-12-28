import KSVacuum.EllipticOdd

/-!
# A logarithmic series estimate with a distance cutoff
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open Filter
variable {R C : ℝ} {x : ℂ} {v : ℕ → ℂ}

def loss (R : ℝ) := 1 + log R⁻¹

theorem loss_ge (h : 0 < R) (l : R ≤ 1) : 1 ≤ loss R :=
  le_add_of_nonneg_right (log_nonneg (one_le_inv₀ h |>.mpr l))

theorem log_step (n : ℕ) :
    1/((n:ℝ)+1) ≤ 2*(log (n+1+1:ℝ) - log (n+1:ℝ)) := by
  let t := (n:ℝ)+1
  have d : 1 ≤ t := by simp [t]
  have p : 0 < t := by linarith
  have s := log_le_sub_one_of_pos (show 0 < t/(t+1) by positivity)
  rw [log_div p.ne' (by positivity)] at s
  have a : 1/t ≤ 2*(1-t/(t+1)) := by field_simp; linarith
  exact a.trans (by change _ ≤ 2*(log (t+1)-log t); linarith)

theorem log_sum (h : 0 ≤ C) (l : ∀ n : ℕ, ((n:ℝ)+1) * ‖v n‖ ≤ C) (m : ℕ) :
    ‖∑ n ∈ range m, v n‖ ≤ 2*C * log (m+1:ℝ) := by
  let f := fun n : ℕ => 2*C * log (n+1:ℝ)
  have q (n : ℕ) : ‖v n‖ ≤ f (n+1) - f n := by
    have d : ‖v n‖ ≤ C * (1/((n:ℝ)+1)) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
      exact l n
    apply (d.trans (mul_le_mul_of_nonneg_left (log_step n) h)).trans_eq
    simp only [f,Nat.cast_add,Nat.cast_one]
    ring
  apply ((norm_sum_le _ _).trans (sum_le_sum fun n _ => q n)).trans_eq
  rw [sum_range_sub]
  simp [f]

theorem tail_step (hp : 0 < R) {t y : ℝ} (p : 0 < t) (d : 0 ≤ y)
    (l : R*(t+1)^2*y ≤ C) :
    y ≤ (C/R)/t - (C/R)/(t+1) := by
  field_simp
  linarith only [l,mul_nonneg (mul_pos hp (by positivity : 0 < t+1)).le d]

theorem tail_sum (hp : 0 < R) (h : 0 ≤ C)
    (l : ∀ n : ℕ, R*((n:ℝ)+1)^2 * ‖v n‖ ≤ C) (s : HasSum v x)
    (m : ℕ) (p : R⁻¹ ≤ m) : ‖x - ∑ n ∈ range m, v n‖ ≤ C := by
  have q := (hasSum_nat_add_iff' m).mpr s
  have d : 0 < (m:ℝ) := (inv_pos.mpr hp).trans_le p
  apply le_of_tendsto q.tendsto_sum_nat.norm
  apply Eventually.of_forall
  intro M
  let F := fun n : ℕ => (C/R)/((n:ℝ)+m)
  have a (n : ℕ) : ‖v (n+m)‖ ≤ F n - F (n+1) := by
    have j := l (n+m)
    rw [Nat.cast_add] at j
    have k := tail_step hp (by positivity : 0 < (n:ℝ)+m) (norm_nonneg _) j
    simpa only [F,Nat.cast_add,Nat.cast_one,add_right_comm (n:ℝ) 1 (m:ℝ)] using k
  apply ((norm_sum_le _ _).trans (sum_le_sum fun n _ => a n)).trans
  rw [sum_range_sub']
  apply (sub_le_self _ (show 0 ≤ F M by unfold F; positivity)).trans
  simp only [F,Nat.cast_zero,zero_add,div_le_iff₀ d]
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left p h

theorem logarithmic (hp : 0 < R) (hr : R ≤ 1) (h : 0 ≤ C)
    (l : ∀ n : ℕ, ((n:ℝ)+1) * ‖v n‖ ≤ C)
    (q : ∀ n : ℕ, R*((n:ℝ)+1)^2 * ‖v n‖ ≤ C) (s : HasSum v x) :
    ‖x‖ ≤ 5*C * loss R := by
  let m := ⌈R⁻¹⌉₊
  have a := tail_sum hp h q s m (Nat.le_ceil _)
  have b := log_sum h l m
  have c : (m:ℝ)+1 ≤ 3*R⁻¹ := by
    have e : (m:ℝ) < R⁻¹+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [e,(one_le_inv₀ hp).mpr hr]
  have w := log_le_log (by positivity) c
  rw [log_mul (by norm_num) (by positivity)] at w
  have u : log (m+1:ℝ) ≤ 2+log R⁻¹ := by linarith only [w,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have j := norm_le_norm_sub_add x (∑ n ∈ range m, v n)
  unfold loss
  linarith only [j,a,b,mul_le_mul_of_nonneg_left u h,
    mul_nonneg h (log_nonneg ((one_le_inv₀ hp).mpr hr))]

end KSVacuum.Uneven.Slab.Elliptic
