import KSVacuum.TensorSources
import KSVacuum.InteractionSubstitution
import KSVacuum.InteractionRemainder

/-!
# Uniform closure of the triangular coefficient recursion, Appendices A and B

The only numerical inputs are the common row and descendant constant,
a positive weight exponent, a bound on the assigned quadratic forms,
and bounds on the one-step sources in terms of the earlier entries.
The returned constant depends on none of the grids or the number of steps.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}
open scoped Classical
variable {A B H X Y Z : Type}

variable {U V W : Level}
namespace Ladder
variable (t : Ladder)

abbrev ListData := (j k : ℕ) → t.Family k

def Through (α : ℝ) (N : ℕ) (F : t.ListData) (r : ℕ) (b : ℝ) :=
  ∀ j k, Listed j k → rank j k < r → ∀ i ≤ N, Bounded α (F j k i) b

structure Triangular (α : ℝ) (N : ℕ) (F G : t.ListData)
    (Q : ℝ) (R : ℕ → ℝ → ℝ) : Prop where
  assigned : ∀ i ≤ N, Bounded α (F 0 2 i) Q
  step : ∀ j k, Listed j k → (j,k) ≠ (0,2) → t.Recurrence N j (F j k) (G j k)
  earlier : ∀ j k, Listed j k → (j,k) ≠ (0,2) →
    ∀ b, 0 ≤ b → t.Through α N F (rank j k) b → ∀ i ≤ N,
      Bounded α (G j k i) (R (rank j k) b)

def cap (C α Q : ℝ) (R : ℕ → ℝ → ℝ) : ℕ → ℝ
  | 0 => max 0 Q
  | n+1 =>
    let B := cap C α Q R n
    max B ((∑ k ∈ range 11, envelope C α k) * 4 * max 0 (R n B))

variable {N : ℕ} {F G : t.ListData} {Q : ℝ} {R : ℕ → ℝ → ℝ}

theorem cap_lower (C α Q : ℝ) (R : ℕ → ℝ → ℝ) (n : ℕ) :
    0 ≤ cap C α Q R n ∧ Q ≤ cap C α Q R n := by
  induction n with
  | zero => simp [cap]
  | succ n ih =>
    rw [cap]
    exact ⟨ih.1.trans (le_max_left _ _),ih.2.trans (le_max_left _ _)⟩

theorem induction_bound (h : t.Uniform C α N) (hC : 0 ≤ C) (ha : 0 < α)
    (f : t.Triangular α N F G Q R) (r : ℕ) : t.Through α N F r (cap C α Q R r) := by
  induction r with
  | zero =>
    intro j k l e
    omega
  | succ r ih =>
    intro j k l w i hi
    by_cases e : rank j k < r
    · apply (ih j k l e i hi).mono
      rw [cap]
      exact le_max_left _ _
    have a : rank j k = r := by omega
    by_cases v : (j,k) = (0,2)
    · simp only [Prod.mk.injEq] at v
      rw [v.1,v.2]
      exact (f.assigned i hi).mono (cap_lower C α Q R (r+1)).2
    subst r
    let B := cap C α Q R (rank j k)
    have b : 0 ≤ B := (cap_lower _ _ _ _ _).1
    have g := f.earlier j k l v B b ih
    have p := t.uniform_tensor h hC ha l v (f.step j k l v)
      (le_max_left 0 (R (rank j k) B)) (fun n q => (g n q).mono (le_max_right _ _)) hi
    apply p.mono
    rw [cap]
    apply le_max_of_le_right
    have z : envelope C α k ≤ ∑ b ∈ range 11, envelope C α b :=
      single_le_sum (f := envelope C α) (fun _ _ => (envelope_pos _ _ _).le)
        (mem_range.mpr (by have := l.orders; omega))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z (by norm_num)) (le_max_left _ _)

theorem closure (h : t.Uniform C α N) (hC : 0 ≤ C) (ha : 0 < α)
    (f : t.Triangular α N F G Q R) (l : Listed j k) (hi : i ≤ N) :
    Bounded α (F j k i) (cap C α Q R 55) := by
  have b := l.orders
  exact t.induction_bound h hC ha f _ j k l (by unfold rank; omega) i hi

end Ladder
end KSVacuum.Local
