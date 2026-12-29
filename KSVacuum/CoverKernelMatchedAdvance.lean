import KSVacuum.CoverKernelMatchedStep

/-!
# Advancing one order of the scalar recursion under a period change
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Compare
variable {I J X Y : Type}
    {G : Grid I} {H : Grid J} {p : J → I} {q : Y → X}
    {ρ : X → I} {σ : Y → J} {L S M R α β B C D V E : ℝ}
    {i : I} {j : J} {d : ℕ}

open Coordinates Perturbed.Variance
variable [Fintype I] [Fintype J]
    {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ}
    {x : I → ℝ} {y : J → ℝ}

open Perturbed.Variance.Roots
variable [Fintype X] [Fintype Y]

variable (h : Correspondence G H p q ρ σ L V D d)
    (a : 0 < α) (b : 0 < β) (t : α ≤ β)
    (r : 0 < R) (s : 0 ≤ B) (c : 0 ≤ C)

variable {U : Fields I} {Z : Fields J}
    {W : X → Fields I} {T : Y → Fields J}
    {n k m u w₀ : ℕ}

variable (b₁ : Family G β B ρ U W) (b₂ : Family H β B σ Z T)
    (m₀ : Transferred H p q σ L R α C k U W Z T) (l : k ≤ 2)


def nextPrice (V β B C D R : ℝ) (d : ℕ) :=
  max C (lapPrice V β B C R d + 4*(4*pairPrice V β B C D R d))

theorem next_nonneg (c : 0 ≤ C) (V β B D R : ℝ) (d : ℕ) :
    0 ≤ nextPrice V β B C D R d := c.trans (le_max_left ..)

include h a b t r s c b₁ b₂ m₀ l

theorem Correspondence.pairs (j : Y) (d₀ : k+1+u ≤ 3) :
    Similar H p (σ j) L (R/2) (α/32) (4*(4*pairPrice V β B C D R d))
      (fun x => ∑ n ∈ range (k+1), ∑ w ∈ range (u+1),
        Perturbed.Variance.join (portion U (W (q j)) (min n k) w) (coeff U (k-n) (u-w)) x)
      (fun y => ∑ n ∈ range (k+1), ∑ w ∈ range (u+1),
        Perturbed.Variance.join (portion Z (T j) (min n k) w) (coeff Z (k-n) (u-w)) y) := by
  intro S z e x y g
  have p₀ := h.pair_nonneg b r s c
  refine sum_four_difference (by omega) (mul_nonneg (by norm_num) p₀) (exp_pos _).le ?_
  intro n hn
  rw [mem_range] at hn
  refine sum_four_difference (by omega) p₀ (exp_pos _).le ?_
  intro w hw
  rw [mem_range] at hw
  exact h.quadratic a b t r s c b₁ b₂ m₀ l (n:=min n k) (m:=k-n) (u:=w) (w₀:=u-w) j (min_le_right ..) (by omega) (by omega)
    (by omega) S z e x y g

theorem Correspondence.advance :
    Transferred H p q σ L (R/2/2) (α/32) (nextPrice V β B C D R d) (k+1) U W Z T := by
  intro n hn u hu j S z e x y g
  have q₀ := g.weaken (half_le_self (half_pos r).le)
  rcases Nat.eq_or_lt_of_le hn with d₀|d₀
  · subst n
    have f₀ := h.trace a b t r s c (h.test j (b₁.estimate k l u (by omega) (q j)))
      (b₂.estimate k l u (by omega) j) (m₀ k le_rfl u (by omega) j) S z e x y g
    have f₁ := relax (h.lap_nonneg b r s c) le_rfl
      (mul_le_mul_of_nonneg_right (show -(α/2/2/2) ≤ -(α/32) by linarith only [a]) z) f₀
    have f₂ := h.pairs a b t r s c b₁ b₂ m₀ l j hu S z e x y q₀
    have p₀ : 1 ≤ |2*((k:ℝ)+1)| := by
      rw [abs_of_pos (by positivity)]
      linarith only [Nat.cast_nonneg (α:=ℝ) k]
    simp only [portion]
    rw [← sub_div,abs_div,sub_sub_sub_comm]
    apply (div_le_self (abs_nonneg _) p₀).trans
    apply (abs_sub _ _).trans
    apply (add_le_add f₁ f₂).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le
  exact relax c (le_max_left ..)
    (mul_le_mul_of_nonneg_right (by linarith only [a]) z)
    (m₀ n (by omega) u hu j S z e x y (q₀.weaken (half_le_self r.le)))

end Compare

end KSVacuum.Hessian.Cover
