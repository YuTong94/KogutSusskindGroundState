import KSVacuum.TensorLadder

/-!
# Inhomogeneous diagonal iteration

The zeroth source is the initial tensor. All other sources are the
new contributions from earlier entries in the triangular list.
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
variable {N a b : ℕ}

abbrev Family (k : ℕ) := (i : ℕ) → Tensor (t.level i) k

structure Recurrence (N j : ℕ) (F G : t.Family k) : Prop where
  initial : F 0 = G 0
  step : ∀ i < N, F (i+1) = (t.step i).diag j k (F i) + G (i+1)

theorem iterate {F G : t.Family k} (h : t.Recurrence N j F G) (q : n ≤ N) :
    F n = ∑ a ∈ range (n+1), t.send j k a n (G a) := by
  induction n with
  | zero => simp [h.initial,send_self]
  | succ n ih =>
    rw [h.step n q,ih (by omega),map_sum,sum_range_succ _ (n+1),send_self,LinearMap.id_apply]
    congr 1
    apply sum_congr rfl
    intro a ha
    rw [← LinearMap.comp_apply,send_step _ _ _ (Nat.le_of_lt_succ (mem_range.mp ha))]

def envelope (C α : ℝ) (k : ℕ) := max 1 (decayCost C α k * cost (1/2) k)

theorem envelope_pos (C α : ℝ) (k : ℕ) : 0 < envelope C α k :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem source (h : t.Uniform C α N) (hC : 0 ≤ C) (ha : 0 < α)
    (e : a ≤ b) (q : b ≤ N) (l : Listed j k) (v : (j,k) ≠ (0,2))
    {B : ℝ} (hB : 0 ≤ B) {G : Tensor (t.level a) k} (g : Bounded α G B) :
    Bounded α (t.send j k a b G) (envelope C α k * (3/4)^(b-a) * B) := by
  rcases e.eq_or_lt with rfl|m
  · rw [send_self,LinearMap.id_apply,Nat.sub_self,pow_zero,mul_one]
    exact g.mono (le_mul_of_one_le_left hB (le_max_left _ _))
  rw [send,dite_eq_left m]
  apply ((h a b m q).rate hC ha hB g l v (t.pitch h m q)).mono
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hB

theorem uniform_tensor (h : t.Uniform C α N) (hC : 0 ≤ C) (ha : 0 < α)
    (l : Listed j k) (v : (j,k) ≠ (0,2)) {F G : t.Family k}
    (f : t.Recurrence N j F G) {B : ℝ} (hB : 0 ≤ B) (g : ∀ i ≤ N, Bounded α (G i) B)
    (q : n ≤ N) : Bounded α (F n) (envelope C α k * 4 * B) := by
  rw [t.iterate f q]
  apply (Bounded.sum _ _ (fun i => envelope C α k * (3/4)^(n-i) * B)
    (fun i hi => t.source h hC ha (Nat.le_of_lt_succ (mem_range.mp hi)) q l v hB
      (g i (by have := mem_range.mp hi; omega)))).mono
  rw [← sum_mul,← mul_sum]
  have e := sum_range_reflect (fun i => (3/4:ℝ)^i) (n+1)
  simp only [Nat.add_sub_cancel] at e
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (series _) (envelope_pos _ _ _).le) hB

end Ladder
end KSVacuum.Local
