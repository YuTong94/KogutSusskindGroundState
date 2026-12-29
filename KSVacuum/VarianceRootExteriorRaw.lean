import KSVacuum.VarianceRootExteriorHessian
import KSVacuum.VarianceRootRaw

/-!
# Exterior comparison of the interaction and Haar input roots
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable {P : Mesh k N M T n m l} {x : Vert N M T} {v : Vert n m l}
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
open Perturbed.Variance.Roots
variable {w : Window k} {α β B μ : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ} {S : ℕ}
  (b : Curvature V w.parent) (b' : Curvature W w.parent) (h : ‖u‖ ≤ w.core)
  (p : 0 < α) (l₀ : μ ≤ α) (a : Agree v S V W)
variable {G : Entries} {A : ℝ} (s₀ : Series.Admissible G α A) (P x)

def rawChangeCost (w : Window k) (α A : ℝ) :=
  2 * rawPrice w α A * exp (8*α)

theorem rawChange_nonneg (w : Window k) (α A : ℝ) : 0 ≤ rawChangeCost w α A :=
  mul_nonneg (mul_nonneg zero_le_two (rawPrice_nonneg ..)) (exp_pos _).le

include b b' h p s₀

theorem interaction_change {i : ℕ} (hi : i ≤ 3) (e : Agree (P.parentCell x) S V W) :
    |P.interactionRoot w G V (i+1) x u - P.interactionRoot w G W (i+1) x u| ≤
      2 * interactionPrice w α A i * exp (-(16*α)*S) := by
  rw [interactionRoot,interactionRoot,← sum_sub_distrib,interactionPrice,mul_sum,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  rw [mem_Icc] at hd
  have t := s₀ (i+1) d (by unfold Local.Listed; omega) (by simp)
  have q := P.root_exterior x w (jetBound w 0) b h t p (tensor_nonneg t) Fin.elim0 S b' e
  rw [at_empty,at_empty] at q
  apply q.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      ((le_max_right ..).trans (order_le (by norm_num : 0 ≤ 8) (actionPrice w d α A)))
      zero_le_two) (exp_pos _).le

theorem raw_agree (t : P.RawRoot) (i : ℕ) (e : Agree (P.rawCell t) S V W) (hs : 8 ≤ S) :
    |P.rawTerm w G V t i u - P.rawTerm w G W t i u| ≤
      2 * rawPrice w α A * exp (-(16*α)*S) := by
  have n := mul_nonneg (mul_nonneg zero_le_two (rawPrice_nonneg w α A)) (exp_pos (-(16*α)*S)).le
  cases t with
  | inl x =>
    simp only [rawTerm,Sum.elim_inl]
    split
    · rename_i hi
      apply (P.interaction_change x b b' h p s₀ hi e).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((order_le hi (interactionPrice w α A)).trans
          (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)))
          zero_le_two) (exp_pos _).le
    rwa [sub_self,abs_zero]
  | inr j =>
    have g : P.haarRoot w V j u = P.haarRoot w W j u :=
      (P.haar_short (jetBound w 0) j).local_eq (e.mono hs) (fun _ _ => rfl)
    simp only [rawTerm,Sum.elim_inr]
    split
    · simpa only [g,sub_self,abs_zero] using n
    rwa [sub_self,abs_zero]

include l₀ a in
theorem raw_exterior (t : P.RawRoot) (i : ℕ) :
    |P.rawTerm w G V t i u - P.rawTerm w G W t i u| ≤
      rawChangeCost w α A * depthWeight P.scalarGrid μ (P.representative v) S (P.rawLabel t) := by
  let L := S-P.scalarGrid.dist (P.representative v) (P.rawLabel t)
  have q : 0 ≤ 2*rawPrice w α A := mul_nonneg zero_le_two (rawPrice_nonneg ..)
  rw [rawChangeCost,depthWeight,mul_assoc (2*rawPrice w α A),← exp_add]
  by_cases l : 8 ≤ L
  · have m : P.scalarGrid.dist (P.representative v) (P.rawLabel t) ≤ S := by unfold L at l; omega
    have e := move_depth (P.rawLabel t) a m
    rw [rawLabel,P.representative_location] at e
    apply (P.raw_agree b b' h p s₀ t i e l).trans
    apply mul_le_mul_of_nonneg_left _ q
    apply exp_le_exp.mpr
    change -(16*α)*(L:ℝ) ≤ 8*α + -μ*L
    linarith only [p,mul_le_mul_of_nonneg_right l₀ (Nat.cast_nonneg L : (0:ℝ) ≤ L),
      mul_nonneg p.le (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  apply (abs_sub _ _).trans
  apply (add_le_add (P.raw_test b h p s₀ t i).value (P.raw_test b' h p s₀ t i).value).trans
  rw [← two_mul]
  apply le_mul_of_one_le_right q (one_le_exp_iff.mpr ?_)
  change 0 ≤ 8*α + -μ*L
  have y : (L:ℝ) ≤ 8 := by exact_mod_cast le_of_not_ge l
  linarith only [mul_le_mul_of_nonneg_left y p.le,
    mul_le_mul_of_nonneg_right l₀ (Nat.cast_nonneg L : (0:ℝ) ≤ L)]

end KSVacuum.Haar.Forest.Rect.Mesh
