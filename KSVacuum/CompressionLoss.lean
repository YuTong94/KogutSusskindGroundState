import KSVacuum.ConnectedOutput

/-!
# Uniform compression of a child radius into an output diameter
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}
open scoped Classical
variable {A B H X Y Z : Type}

variable {U V W : Level}
variable {I Ω Ξ : Type} {b c : ℝ}

theorem geometric_sum {q : ℝ} (hq : 0 ≤ q) (hl : q < 1) (n : ℕ) :
    ∑ i ∈ range n, q^i ≤ (1-q)⁻¹ := by
  rw [geom_sum_eq hl.ne,show (q^n-1)/(q-1) = (1-q^n)/(1-q) by
    rw [← neg_sub q 1,← neg_sub (q^n) 1,neg_div_neg_eq],← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hq _)) (by linarith)

theorem radial_sum [Fintype Ω] (s : Finset Ω) (r : Ω → ℕ) (f : Ω → ℝ) {q : ℝ}
    (hq : 0 ≤ q) (hl : q < 1) (hb : 0 ≤ b)
    (h : ∀ m, ∑ w ∈ s with r w = m, f w ≤ b*q^m) :
    ∑ w ∈ s, f w ≤ b*(1-q)⁻¹ := by
  have l : ∀ w ∈ s, r w ∈ range (s.sup r + 1) :=
    fun w hw => mem_range.mpr (Nat.lt_succ_of_le (le_sup hw))
  rw [← sum_fiberwise_of_maps_to l]
  apply le_trans (sum_le_sum fun m _ => h m)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (geometric_sum hq hl _) hb

def fixedPrice (α C : ℝ) (k : ℕ) :=
  C^2 * cost (α/10) (2*k) * exp (2*α*C)

theorem fixedPrice_nonneg (h : 0 < α) (C : ℝ) (k : ℕ) : 0 ≤ fixedPrice α C k :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (cost_pos (by positivity) _).le) (exp_pos _).le

theorem compression (ha : 0 < α) (hp : 5 ≤ p) (C : ℝ) (k n : ℕ) :
    (C*(1+(n:ℝ))^k)^2 * exp (2*α*(2*n/p+C)) ≤
      fixedPrice α C k * exp (-α/10)^n * exp (α*n) := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hα : 0 < α/10 := by positivity
  have s : 2*(n:ℝ)/p ≤ 2*(n:ℝ)/5 := by gcongr
  have t := mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 2*α)
  rw [mul_pow,← pow_mul,mul_comm k 2,← exp_natCast_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (polynomial hα (2*k) hn) (sq_nonneg C)) (exp_pos _).le)
  unfold fixedPrice
  have m := cost_pos hα (2*k)
  rw [← mul_assoc, mul_assoc (C^2 * _),mul_assoc (C^2 * cost _ _ * _),
    mul_assoc (C^2 * cost _ _)]
  simp only [← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by linarith)

end KSVacuum.Local
