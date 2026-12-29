import KSVacuum.VarianceRootExteriorLayer

/-!
# A complete variance step retains decay in the exterior depth
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} {G : Hessian.Grid I} {i j k a : I}
  {α β γ η B C D M L V R : ℝ} {S d n : ℕ}
  {x y z : I → ℝ} {f g : (I → ℝ) → ℝ}
  {H K P Q : Mat I}
  (p : 0 < α) (q : 0 < β) (l : α ≤ β)
variable [Fintype I] (geo : G.Growth V d) (v : 0 ≤ V)
variable (r : 0 < R) (b : 0 ≤ B) (c : 0 ≤ C)
  (u : ∀ x, Test x 4 (attenuate G β i) B f)
  (w : ∀ x, Test x 4 (attenuate G β i) B g)
  (m : ∀ y ∈ closedBall 0 R, |f y - g y| ≤ C * depthWeight G α a S i)
variable {J : Type} [Fintype J] {ρ : J → I} (o : Occupancy ρ D) (hD : 0 ≤ D)
  {Y Z : J → (I → ℝ) → ℝ}
variable {p₀ : (I → ℝ) → I → ℝ} {U U' : Fields I} {W W' : J → Fields I} {s t k₀ r₀ r₁ : ℕ}
variable (z₀ : ComparedRoots G V β B D d p₀ ρ U W U' W')
  (z₁ : LayerChange G α a S R C t ρ U W U' W')
  (tt : t ≤ 2)


theorem sum_four_difference {X Y : ℕ → ℝ} (e : n ≤ 3) (b : 0 ≤ C) (m : 0 ≤ L)
    (h : ∀ i ∈ range (n+1), |X i - Y i| ≤ C * L) :
    |(∑ i ∈ range (n+1), X i) - ∑ i ∈ range (n+1), Y i| ≤ (4*C) * L := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul,mul_assoc (4:ℝ)]
  have v : ((range (n+1)).card : ℝ) ≤ 4 := by
    rw [card_range]
    exact_mod_cast show n+1 ≤ 4 by omega
  exact mul_le_mul_of_nonneg_right v (mul_nonneg b m)

def stepChange (V β B C D R : ℝ) (d : ℕ) :=
  max C (traceChange V β B C R d + 4*(4*joinedChange V β B C D R d))

include c in
theorem step_nonneg (V β B D R : ℝ) (d : ℕ) : 0 ≤ stepChange V β B C D R d :=
  c.trans (le_max_left ..)

namespace ComparedRoots
include p l r c z₀ z₁ tt

theorem pairs (j : J) (hx : x ∈ closedBall 0 (R/2)) (h : t+1+r₀ ≤ 3) :
    |(∑ k ∈ range (t+1), ∑ b ∈ range (r₀+1),
        join (portion U (W j) (min k t) b) (coeff U (t-k) (r₀-b)) x) -
      ∑ k ∈ range (t+1), ∑ b ∈ range (r₀+1),
        join (portion U' (W' j) (min k t) b) (coeff U' (t-k) (r₀-b)) x| ≤
      (4*(4*joinedChange V β B C D R d)) * depthWeight G (α/2/2/2) a S (ρ j) := by
  have m := z₀.joined_nonneg r c
  refine sum_four_difference (by omega) (mul_nonneg (by norm_num) m) depth_pos.le ?_
  intro k hk
  rw [mem_range] at hk
  refine sum_four_difference (by omega) m depth_pos.le ?_
  intro b hb
  rw [mem_range] at hb
  exact z₀.pair p l r c z₁ tt j hx (min_le_right ..) (by omega) (by omega) (by omega)

theorem advance :
    LayerChange G (α/2/2/2) a S (R/2/2) (stepChange V β B C D R d) (t+1) ρ U W U' W' := by
  intro s hs r₀ h j x hx
  have hx' := closedBall_subset_closedBall (half_le_self (half_pos r).le) hx
  rcases Nat.eq_or_lt_of_le hs with h₀|h₀
  · subst s
    have y := lap_comparison p z₀.exponent z₀.geometry z₀.volume r z₀.price c
      (z₀.control t tt r₀ (by omega) j) (z₀.control' t tt r₀ (by omega) j)
      (z₁ t le_rfl r₀ (by omega) j) hx
    have f := z₀.pairs p l r c z₁ tt j hx' h
    have u : 1 ≤ |2*((t:ℝ)+1)| := by
      rw [abs_of_pos (by positivity)]
      linarith [(Nat.cast_nonneg (α := ℝ) t)]
    simp only [portion]
    rw [← sub_div,abs_div,sub_sub_sub_comm]
    apply (div_le_self (abs_nonneg _) u).trans
    apply (abs_sub _ _).trans
    apply (add_le_add y f).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) depth_pos.le
  apply (z₁ s (by omega) r₀ h j x
    (closedBall_subset_closedBall (half_le_self r.le) hx')).trans
  exact mul_le_mul (le_max_left ..) (depth_mono (by linarith) a S (ρ j)) depth_pos.le
    (step_nonneg c ..)

end ComparedRoots

end KSVacuum.Perturbed.Variance.Roots
