import KSVacuum.HeatTrace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Summing losses down a list of scales

No lower bound on the last spacing or upper bound on the length of the
list is needed. The exponent q = 1/50 permits an elementary bound by
any integral power of the spacing.
-/

noncomputable section
open Real Finset
namespace KSVacuum.Scales

def q : ℝ := 1/50
def tail (c r : ℝ) := exp (-c * r ^ (-q))
@[irreducible] def constant (c : ℝ) (k : ℕ) : ℝ := (Nat.factorial (k*50) : ℝ) / c^(k*50)

theorem constant_pos {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 < constant c k := by
  unfold constant
  positivity

theorem tail_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (k : ℕ) :
    tail c r ≤ constant c k * r^k := by
  have e := pow_div_factorial_le_exp (c * r ^ (-q)) (by positivity) (k*50)
  rw [mul_pow, ← rpow_mul_natCast hr.le, show -q * ((↑(k*50:ℕ)):ℝ) = -↑k by
    push_cast; unfold q; ring, rpow_neg hr.le, rpow_natCast] at e
  rw [tail, neg_mul, exp_neg, constant, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hf := Nat.factorial_pos (k*50)
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity))
  field_simp
  exact le_rfl

theorem sum_spacing {r : ℕ → ℝ} (n : ℕ) (hpos : ∀ i, 0 ≤ r i)
    (h : ∀ i < n, 2*r (i+1) ≤ r i) :
    ∑ i ∈ range n, r i ≤ 2*r 0 := by
  have e : ∑ i ∈ range n, r i ≤ 2*r 0 - 2*r n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      linarith [ih (fun i hi => h i (by omega)), h n (by omega)]
  linarith [hpos n]

theorem loss_one {C V c r v : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hr : 0 < r) (hv : 0 ≤ v) (hb : v*r^3 ≤ V) :
    C*v*(r^4 + tail c r) ≤ C*V*(1 + constant c 4)*r := by
  calc
    _ ≤ C*v*(r^4 + constant c 4 * r^4) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (tail_le hc hr 4)) (by positivity)
    _ = C*(v*r^3)*(1 + constant c 4)*r := by ring
    _ ≤ _ := by
      have hp := constant_pos hc 4
      gcongr

def lossCap (C V c b : ℝ) := C*V*(1 + constant c 4)*(2*b)

theorem losses {C V c b : ℝ} {v r L : ℕ → ℝ} (n : ℕ) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hc : 0 < c) (hpos : ∀ i, 0 < r i) (hstart : r 0 ≤ b)
    (h : ∀ i < n, 2*r (i+1) ≤ r i)
    (hv : ∀ i < n, 0 ≤ v i ∧ v i*(r i)^3 ≤ V)
    (hL : ∀ i < n, L i ≤ C * v i * (r i^4 + tail c (r i))) :
    ∑ i ∈ range n, L i ≤ lossCap C V c b := by
  unfold lossCap
  have h₁ := constant_pos hc 4
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((sum_spacing n (fun i => (hpos i).le) h).trans
      (mul_le_mul_of_nonneg_left hstart (by norm_num))) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  exact (hL i hi').trans (loss_one hC hc (hpos i) (hv i hi').1 (hv i hi').2)

end KSVacuum.Scales
