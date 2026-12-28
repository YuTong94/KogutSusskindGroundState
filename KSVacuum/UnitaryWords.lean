import KSVacuum.Padding

/-!
# Ordered products of the local terms

A word of length n is represented by n coefficient labels. Expansion
uses no commutativity assumption on the operators.
-/

noncomputable section
open Finset
namespace KSVacuum.LCU

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type} {n : ℕ} {w : ι → ℝ} {u : ι → E →L[ℂ] E}

def word (u : ι → E →L[ℂ] E) : (n : ℕ) → (Fin n → ι) → E →L[ℂ] E
  | 0, _ => 1
  | n+1, v => u (v 0) * word u n (Fin.tail v)

def productWeight (w : ι → ℝ) (n : ℕ) (a : Fin n → ι) := ∏ i, w (a i)

theorem product_positive (h : ∀ i, 0 ≤ w i) (n : ℕ) (a : Fin n → ι) :
    0 ≤ productWeight w n a := prod_nonneg fun _ _ => h _

theorem word_unitary (h : ∀ i, u i ∈ unitary (E →L[ℂ] E)) (n : ℕ) (a : Fin n → ι) :
    word u n a ∈ unitary (E →L[ℂ] E) := by
  induction n with
  | zero => exact (unitary _).one_mem
  | succ n ih => exact (unitary _).mul_mem (h _) (ih _)

variable [Fintype ι]

theorem product_total (w : ι → ℝ) (n : ℕ) :
    ∑ a, productWeight w n a = (∑ i, w i)^n := by
  unfold productWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) i => w i)]
  simp

omit [CompleteSpace E] in
theorem expand_power (w : ι → ℝ) (u : ι → E →L[ℂ] E) (n : ℕ) :
    combine (productWeight w n) (word u n) = (combine w u)^n := by
  induction n with
  | zero =>
    rw [combine,Fintype.sum_unique]
    simp [productWeight,word]
  | succ n ih =>
    rw [pow_succ',← ih,combine,combine,combine,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ι)),Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [word,Fin.consEquiv_apply,Fin.cons_zero,Fin.tail_cons,productWeight,
      Fin.prod_univ_succ,Fin.cons_succ,Complex.ofReal_mul,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (w i:ℂ)]

end KSVacuum.LCU
