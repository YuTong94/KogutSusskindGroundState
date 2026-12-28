import KSVacuum.InteractionGeometric

/-!
# The maximum exponential weight on tensor legs

A single leg carries the weight. This is what keeps the compressed
exponent independent of the degree.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}
open scoped Classical
variable {A B H X Y Z : Type}

abbrev Legs (A : Type) (k : ℕ) := Fin k → A

def radius (d : A → ℕ) (v : Legs A k) := univ.sup (fun i => d (v i))

def weight (α : ℝ) (d : A → ℕ) (v : Legs A k) :=
  exp (α * (radius d v:ℝ))

theorem weight_pos (α : ℝ) (d : A → ℕ) (v : Legs A k) : 0 < weight α d v := exp_pos _

theorem radial (d : A → ℕ) (v : Legs A k) (i : Fin k) : d (v i) ≤ radius d v :=
  le_sup (f := fun i => d (v i)) (mem_univ i)

theorem farthest (hk : 0 < k) (d : A → ℕ) (v : Legs A k) :
    weight α d v ≤ ∑ i, exp (α * d (v i)) := by
  have l : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  obtain ⟨i,hi,h⟩ := exists_mem_eq_sup _ l (fun i => d (v i))
  rw [weight,radius,h]
  exact single_le_sum (f := fun i => exp (α*d (v i))) (fun _ _ => (exp_pos _).le) hi

variable [Fintype A]

def decorate (α : ℝ) (d : A → ℕ) (f : Fin k → A → ℝ) (i j : Fin k) (a : A) :=
  (if i = j then exp (α*d a) else 1) * |f j a|

omit [Fintype A] in
theorem decorated_prod (d : A → ℕ) (f : Fin k → A → ℝ) (i : Fin k) (v : Legs A k) :
    (∏ j, decorate α d f i j (v j)) = exp (α * d (v i)) * ∏ j, |f j (v j)| := by
  unfold decorate
  rw [prod_mul_distrib]
  simp

theorem single_leg (d : A → ℕ) (f : Fin k → A → ℝ) {b t : ℝ} (h : ∀ i, ∑ a, |f i a| ≤ b)
    (l : ∀ i, ∑ a, exp (α*d a) * |f i a| ≤ t*b) (i : Fin k) :
    ∑ v : Legs A k, exp (α*d (v i)) * (∏ j, |f j (v j)|) ≤ t*b^k := by
  simp_rw [← decorated_prod d f i]
  rw [← Fintype.prod_sum (decorate α d f i)]
  calc
    _ ≤ ∏ j : Fin k, (if i = j then t else 1) * b := by
      apply prod_le_prod₀
      · intro j _
        apply sum_nonneg
        intro a _
        unfold decorate
        split <;> positivity
      intro j _
      by_cases w : i = j
      · simpa [decorate,w] using l j
      simpa [decorate,w] using h j
    _ = t*b^k := by rw [prod_mul_distrib]; simp

theorem legs (hk : 0 < k) (d : A → ℕ) (f : Fin k → A → ℝ) {b t : ℝ}
    (h : ∀ i, ∑ a, |f i a| ≤ b)
    (l : ∀ i, ∑ a, exp (α*d a) * |f i a| ≤ t*b) :
    ∑ v : Legs A k, weight α d v * (∏ j, |f j (v j)|) ≤ (k:ℝ)*(t*b^k) := by
  calc
    _ ≤ ∑ v : Legs A k, ∑ i, exp (α*d (v i)) * (∏ j, |f j (v j)|) := by
      apply sum_le_sum
      intro v _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (farthest hk d v) (by positivity)
    _ = ∑ i, ∑ v : Legs A k, exp (α*d (v i)) * (∏ j, |f j (v j)|) := sum_comm
    _ ≤ ∑ _ : Fin k, t*b^k := sum_le_sum fun i _ => single_leg d f h l i
    _ = _ := by simp

end KSVacuum.Local
