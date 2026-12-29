import KSVacuum.RootedJetMixed

/-!
# Absolute convergence after substituting any finite family of linear tree readings
-/

noncomputable section
open Filter Topology Metric Finset
open scoped ContDiff Classical Quaternion
namespace KSVacuum.Haar.Forest.Rect.Jets

open Atlas TreeChart TreeChart.Series Perturbed.Variance.Roots
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow hiding reading
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N M T d r : ℕ} {α C : ℝ} {P : Coefficient d}
  {u : E} {W : E → Edge N M T → GroupQ}
  (h : ∀ n, ∃ D, ∀ e, Link n (fun t => W t e) D)
  (v : Energy.Lattice) (s : Controlled P α C) (p : 0 < α) (z : W u = 1)
variable [NeZero N] [NeZero M] [NeZero T]
variable (Y : Fin d → Edge N M T → ℍ) (I : Slots d)

theorem tree_potential (A : Edge N M T → ℍ) (x : Vert N M T) {z : Fin 3 → ℤ}
    (b : InBox z r) :
    ‖potential x z A‖ ≤ 3 * (r:ℝ) * ‖A‖ := by
  apply (potential_bound x z (norm_le_pi_norm A)).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact_mod_cast (show TreeChart.length z ≤ 3*r by
    have := b 0
    have := b 1
    have := b 2
    unfold TreeChart.length
    omega)

theorem tree_reading (A : Edge N M T → ℍ) (e : Series.Slot)
    (b : Size (displace v (origin e.1)) e.1.2.1 r) :
    |(reading v A e.2 e.1).re| ≤ 14 * ‖A‖ * ((r:ℝ)+1) := by
  rw [reading,Complex.ofReal_re,← Real.norm_eq_abs]
  refine (colour_bound _ _).trans ?_
  rw [TreeChart.circulation]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (norm_add_le ..) (tree_potential A _ b.2)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add (tree_potential A _ b.1) (norm_le_pi_norm A _)) _)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  linarith [norm_nonneg A,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (norm_nonneg A)]

include p in
theorem reading_product :
    |∏ i, (reading v (Y i) (I i).2 (I i).1).re| ≤
      (14*‖Y‖)^d * moment d α * weight α v I := by
  rw [abs_prod]
  calc
    _ ≤ ∏ _ : Fin d, 14 * ‖Y‖ * ((reach v I:ℝ)+1) := by
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i _
      exact (tree_reading v (Y i) (I i) (within v I i)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_le_pi_norm Y i)
          (by norm_num)) (by positivity))
    _ = (14*‖Y‖)^d * ((reach v I:ℝ)+1)^d := by
      rw [prod_const,card_univ,Fintype.card_fin,mul_pow]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (power_bound p d _ (Nat.cast_nonneg _)) (by positivity)

include s p in
theorem reading_summable :
    Summable (fun I => P v I * ∏ i, (reading v (Y i) (I i).2 (I i).1).re) := by
  refine Summable.of_norm_bounded ((s v).1.mul_left ((14*‖Y‖)^d * moment d α)) (fun I => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul_of_nonneg_left (reading_product v p Y I) (abs_nonneg _)).trans_eq ?_
  ring

end KSVacuum.Haar.Forest.Rect.Jets
