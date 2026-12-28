import KSVacuum.UnitaryWords

/-!
# The segment length register

Choose a degree j in {0,...,k}, then j independent coefficient labels.
The resulting linear combination is exactly the Taylor polynomial.
-/

noncomputable section
open Finset
namespace KSVacuum.LCU

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type} {k : ℕ} {w : ι → ℝ} {u : ι → E →L[ℂ] E}

abbrev Label (ι : Type) (k : ℕ) := Σ j : Fin (k+1), (Fin j.val → ι)

def coefficient (w : ι → ℝ) (k : ℕ) (a : Label ι k) :=
  productWeight w a.1.val a.2 / (a.1.val.factorial:ℝ)

def gate (u : ι → E →L[ℂ] E) (k : ℕ) (a : Label ι k) := word u a.1.val a.2

theorem coefficient_pos (h : ∀ i, 0 ≤ w i) (k : ℕ) (a : Label ι k) :
    0 ≤ coefficient w k a := div_nonneg (product_positive h _ _) (by positivity)

theorem gate_unitary (h : ∀ i, u i ∈ unitary (E →L[ℂ] E)) (k : ℕ) (a : Label ι k) :
    gate u k a ∈ unitary (E →L[ℂ] E) := word_unitary h _ _

variable [Fintype ι]

theorem coefficient_sum (w : ι → ℝ) (k : ℕ) :
    ∑ a, coefficient w k a = mass (∑ i, w i) k := by
  rw [Fintype.sum_sigma,mass,sum_range]
  refine sum_congr rfl fun j _ => ?_
  simp only [coefficient,← sum_div,product_total]

omit [CompleteSpace E] in
theorem taylor_combination (w : ι → ℝ) (u : ι → E →L[ℂ] E) (k : ℕ) :
    combine (coefficient w k) (gate u k) = taylor (combine w u) k := by
  rw [combine,Fintype.sum_sigma,taylor,sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [series,← expand_power,combine,smul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [coefficient,gate,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast,
    smul_smul,div_eq_inv_mul]

theorem coefficient_budget (h : ∀ i, 0 ≤ w i) (hl : ∑ i, w i ≤ Real.log 2) (k : ℕ) :
    ∑ a, coefficient w k a ≤ 2 := by
  rw [coefficient_sum]
  exact mass_budget (sum_nonneg fun _ _ => h _) hl _

theorem label_bound (ι : Type) [Fintype ι] (k : ℕ) :
    Fintype.card (Label ι k) ≤ (k+1)*(Fintype.card ι+1)^k := by
  unfold Label
  rw [Fintype.card_sigma]
  apply le_trans (b := ∑ _j : Fin (k+1), (Fintype.card ι+1)^k)
  · refine sum_le_sum fun j _ => ?_
    rw [Fintype.card_fun,Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (by omega) j.is_le)
  simp

end KSVacuum.LCU
