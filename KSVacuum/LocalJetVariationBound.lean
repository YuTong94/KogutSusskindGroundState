import KSVacuum.LocalJetWeight
import KSVacuum.HessianShell

/-!
# Variation of a localized observable under a radially growing perturbation
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance

variable {I : Type} [Fintype I] {x y u : I → ℝ} {n r : ℕ}
  {f : (I → ℝ) → ℝ} {B C V α η R : ℝ} {G : Grid I} {i : I}

theorem Test.weighted_apply (a : Test u n (attenuate G α i) B f)
    (hn : 1 ≤ n) (geo : G.Growth V r) (hV : 0 ≤ V) (p : 0 < α)
    (e : η ≤ α/2) (c : 0 ≤ C) (h : ∀ j, |x j| ≤ C * exp (η*G.d i j)) :
    |fderiv ℝ f u x| ≤ B * price V α r * C := by
  have b := a.pos
  rw [← linear_sum,mul_right_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (geo.shell hV p i) (mul_nonneg b c))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  have d : |fderiv ℝ f u (axis j)| ≤ B * attenuate G α i j :=
    ((a.mono (r := 0+1) hn).charged j).value
  apply (mul_le_mul d (h j) (abs_nonneg _) (mul_nonneg b (exp_pos _).le)).trans
  rw [mul_mul_mul_comm,attenuate,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg b c)
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right e (G.nonneg i j)])

theorem Test.variation_on {S : Set (I → ℝ)} (v : Convex ℝ S)
    (a : ∀ u ∈ S, Test u n (attenuate G α i) B f)
    (hn : 1 ≤ n) (geo : G.Growth V r) (hV : 0 ≤ V) (p : 0 < α)
    (e : η ≤ α/2) (c : 0 ≤ C) (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ j, |x j - y j| ≤ C * exp (η*G.d i j)) :
    |f x - f y| ≤ B * price V α r * C := by
  let g := fun t : ℝ => y + t • (x-y)
  have z (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : g t ∈ S := by
    rw [show g t = (1-t) • y + t • x by dsimp [g]; module]
    exact v hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have d (t : ℝ) : HasDerivAt g (x-y) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x-y)).const_add y
  have l : ‖(f ∘ g) 1 - (f ∘ g) 0‖ ≤ B * price V α r * C := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := fun t => fderiv ℝ f (g t) (x-y))
    · intro t ht
      exact (((a _ (z t ht)).smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        t (d t)).hasDerivWithinAt
    intro t ht
    rw [Real.norm_eq_abs]
    exact (a _ (z t ⟨ht.1,ht.2.le⟩)).weighted_apply hn geo hV p e c h
  simpa only [g,Function.comp_apply,one_smul,zero_smul,add_zero,add_sub_cancel,
    Real.norm_eq_abs] using l

theorem Test.variation_bound (a : ∀ u ∈ closedBall 0 R, Test u n (attenuate G α i) B f)
    (hn : 1 ≤ n) (geo : G.Growth V r) (hV : 0 ≤ V) (p : 0 < α)
    (e : η ≤ α/2) (c : 0 ≤ C) (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R)
    (h : ∀ j, |x j - y j| ≤ C * exp (η*G.d i j)) :
    |f x - f y| ≤ B * price V α r * C :=
  Test.variation_on (convex_closedBall _ _) a hn geo hV p e c hx hy h

end KSVacuum.Hessian.Coordinates
