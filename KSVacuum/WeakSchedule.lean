import KSVacuum.TerminalGrid
import KSVacuum.WeakUniform

/-!
# Spatial and temporal terminal counts in the weak regime

The lower bound on b controls the total number of terminal variables.
The induction includes the fractional loss of length at the first pitch.
-/

noncomputable section
namespace KSVacuum.Weak
open Oscillator
variable {x b c : ℝ} {N m L : ℕ} {hm : 1 < m} {q : Threshold}

structure GridAt (m : ℕ) (hm : 1 < m) (N : ℕ) (x b : ℝ) (L : ℕ) : Prop where
  cut : (Plan.manuscript m hm N).2.Cut (x/N) (x/R x^2) b L
  lower : x < b*m*R x^2
  count : (L:ℝ) < m*R x^2
  counts : (R x)^2 ≤ 2*(L:ℝ)
  spacing : ∀ k ∈ (Plan.manuscript m hm N).2.inputs,
    let a := (Plan.manuscript m hm N).2.nominal (x/N) k
    0 < a ∧ a ≤ x/k

/-- No later input has a spacing lying in the interval (b, x/R²]. -/
theorem grid_exists (hm : 1 < m) (hx : 0 < x) (hr : 8 < R x)
    (hn : (m:ℝ)^2 * R x^2 ≤ N) : ∃ L b, GridAt m hm N x b L := by
  have hr' : 0 < R x := by linarith
  have hN : 0 < N := by exact_mod_cast (by positivity : (0:ℝ) < m^2*R x^2).trans_le hn
  have hh : 64 * (x/R x^2) < x := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left (show 64 < R x ^ 2 by nlinarith) hx]
  have e : (m:ℝ)^2 * x ≤ N * (x/R x^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hn hx.le]
  obtain ⟨L,b,g,hb⟩ := Plan.manuscript_cut hm hx (by positivity) hh e
  have h₁ : x < b*m * R x^2 := (div_lt_iff₀ (by positivity)).mp hb
  have h₂ := Plan.nominal_le (by positivity : 0 < x/N)
    (div_mul_cancel₀ x (by positivity : (N:ℝ) ≠ 0)).le g.mem
  rw [g.value] at h₂
  have hl := (Plan.manuscript m hm N).2.positive_input g.mem
  have h₃ := (le_div_iff₀ (by positivity)).mp h₂.2
  refine ⟨L,b,g,h₁,lt_of_mul_lt_mul_left ?_ h₂.1.le,?_,fun _ hk =>
    Plan.nominal_le (by positivity) (div_mul_cancel₀ x (by positivity : (N:ℝ) ≠ 0)).le hk⟩
  · linarith
  · have h₄ := Plan.nominal_lower (Plan.manuscript_cost m hm N).2 hx g.mem
    rw [g.value] at h₄
    have h₅ := (le_div_iff₀ (by positivity)).mp g.le
    exact le_of_mul_le_mul_left (by linarith) h₂.1

namespace GridAt
variable (g : GridAt m hm N x b L)
include g

theorem micro_time (q : Threshold) (c : ℝ) (j : ℕ) :
    ∃ n : ℕ, 32 ∣ n ∧ (0 < c → 0 < x → 0 < j → 0 < n) ∧
      x * (j * q.rounded (c*b/x)) = n * (c * (x/N)) := by
  let f := (Plan.manuscript m hm N).2.factor L
  have hf : 0 < f := Plan.factor_pos _ _
  let n := q.periods (c*b/x)
  refine ⟨n*j*f,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,?_,?_⟩
  · intro hc hx hj
    have := g.cut.pos
    have hn := (q.allowed (by positivity : 0 < c*b/x)).1
    exact Nat.mul_pos (Nat.mul_pos hn hj) hf
  · have : 0 < x := by
      have he := g.cut.value
      have hb := g.cut.pos
      rw [← he, Plan.nominal] at hb
      by_contra! h
      exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h
        (Nat.cast_nonneg N)) (by positivity))) hb
    have h : x/N*f = b := g.cut.value
    change x * (j * ((n:ℝ) * (c*b/x))) = _
    push_cast
    rw [← h]
    field_simp

theorem periods_bound (q : Threshold) (hx : 0 < x) (hc : 0 < c)
    (hd : 32*(c*b/x) ≤ 1) :
    (q.periods (c*b/x):ℝ) ≤ (q.T+1)*m/c * R x^2 := by
  have hb := g.cut.pos
  let n := q.periods (c*b/x)
  have ht := (q.time_bounds (by positivity : 0 < c*b/x)).2
  have ht' : (n:ℝ) * (c*b/x) ≤ q.T + 1 := by
    change (n:ℝ) * (c*b/x) < _ at ht
    linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < c*b/x)
  refine ht'.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left g.lower.le (by linarith [q.pos] : 0 ≤ q.T+1)
  field_simp
  linarith

theorem vertex_bound (q : Threshold) (hx : 0 < x) (hc : 0 < c)
    (hd : 32*(c*b/x) ≤ 1) {n : ℕ} (hn : n ≤ 2*q.periods (c*b/x)) :
    ((L^2*n:ℕ):ℝ) ≤ (2*(q.T+1)*m^3/c) * R x^6 := by
  have e : (n:ℝ) ≤ 2 * ((q.T+1)*m/c * R x^2) :=
    le_trans (by exact_mod_cast hn : (n:ℝ) ≤ 2 * (q.periods (c*b/x):ℝ))
      (mul_le_mul_of_nonneg_left (g.periods_bound q hx hc hd) (by norm_num))
  push_cast
  calc
    _ ≤ ((m:ℝ) * R x^2)^2 * (2 * ((q.T+1)*m/c * R x^2)) := by
      have := g.count
      gcongr
    _ = _ := by ring

end GridAt

end KSVacuum.Weak
