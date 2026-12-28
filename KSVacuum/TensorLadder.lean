import KSVacuum.TensorComposition

/-!
# Products of diagonal maps on a sequence of different grids

Only one constant is used to bound any nonempty product. No estimates
on earlier levels are used in composing the maps.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}
open scoped Classical
variable {A B H X Y Z : Type}

variable {U V W : Level}

structure Ladder where
  level : ℕ → Level
  step : (i : ℕ) → Transfer (level i) (level (i+1))

namespace Ladder
variable (t : Ladder)

def span (a : ℕ) : (b : ℕ) → a < b → Transfer (t.level a) (t.level b)
  | 0,h => False.elim (by omega)
  | b+1,_ => if e : a = b then e.symm ▸ (show Transfer (t.level b) (t.level (b+1)) from t.step b)
    else (span a b (by omega)).combine (t.step b)

theorem span_one (a : ℕ) : t.span a (a+1) (by omega) = t.step a := by
  rw [span,dite_eq_left rfl]

theorem span_succ {a b : ℕ} (h : a < b) : t.span a (b+1) (by omega) =
    (t.span a b h).combine (t.step b) := by rw [span,dite_eq_right h.ne]

def send (j k a b : ℕ) : Tensor (t.level a) k →ₗ[ℝ] Tensor (t.level b) k :=
  if h : a < b then (t.span a b h).diag j k
  else if e : a = b then e ▸ (LinearMap.id : Tensor (t.level a) k →ₗ[ℝ] Tensor (t.level a) k)
  else 0

theorem send_self (j k a : ℕ) : t.send j k a a = LinearMap.id := by simp [send]

theorem send_step (j k : ℕ) {a b : ℕ} (h : a ≤ b) :
    ((t.step b).diag j k).comp (t.send j k a b) = t.send j k a (b+1) := by
  rcases h.eq_or_lt with rfl|l
  · rw [send_self,send,dite_eq_left (by omega),span_one,LinearMap.comp_id]
  rw [send,send,dite_eq_left l,dite_eq_left (by omega),span_succ _ l,Transfer.composition]

def Uniform (C α : ℝ) (N : ℕ) :=
  ∀ a b, ∀ h : a < b, b ≤ N → (t.span a b h).Control C α

theorem pitch {N a b : ℕ} (h : t.Uniform C α N) (l : a < b) (q : b ≤ N) :
    (2:ℝ)^(b-a) ≤ (t.span a b l).pitch := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : a = b
    · subst b
      have u := (h _ _ l q).large
      simpa using u
    have m : a < b := by omega
    have s := (h b (b+1) (by omega) q).large
    rw [span_one] at s
    rw [span_succ _ m,show b+1-a = b-a+1 by omega,pow_succ]
    exact mul_le_mul (ih m (by omega)) s (by norm_num)
      (by linarith [(h a b m (by omega)).large])

end Ladder
end KSVacuum.Local
