import KSVacuum.VarianceRootJetRecursion
import KSVacuum.HessianChartTagBranch
import KSVacuum.RectJetPoint

/-!
# Uniform bounds on mixed derivatives in operator norm
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}

structure Costed (K : ℕ → ℝ) (z : E) (u : E → F) : Prop where
  smooth : ContDiffAt ℝ ∞ u z
  bound : ∀ r : ℕ, ‖iteratedFDeriv ℝ r u z‖ ≤ K r

namespace Costed

variable (a : Costed K z u) (b : Costed L z v)
include a

theorem nonneg (n : ℕ) : 0 ≤ K n := (norm_nonneg _).trans (a.bound n)

theorem value : ‖u z‖ ≤ K 0 := by simpa only [norm_iteratedFDeriv_zero] using a.bound 0

theorem mono (h : ∀ n, K n ≤ L n) : Costed L z u :=
  ⟨a.smooth,fun n => (a.bound n).trans (h n)⟩

theorem replace (e : v =ᶠ[𝓝 z] u) : Costed K z v := by
  refine ⟨a.smooth.congr_of_eventuallyEq e,fun n => ?_⟩
  rw [(e.iteratedFDeriv ℝ n).eq_of_nhds]
  exact a.bound n

theorem derivative : Costed (fun n => K (n+1)) z (fderiv ℝ u) := by
  refine ⟨a.smooth.fderiv_right (by simp),fun n => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact a.bound _

theorem post (q : F →L[ℝ] H) (h : ‖q‖ ≤ 1) : Costed K z (q ∘ u) := by
  refine ⟨q.contDiff.contDiffAt.comp z a.smooth,fun n => ?_⟩
  exact (q.norm_iteratedFDeriv_comp_left a.smooth (by simp)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h).trans (a.bound n))

theorem smul (q : ℝ) (h : |q| ≤ C) :
    Costed (fun n => C * K n) z (fun y => q • u y) := by
  refine ⟨contDiffAt_const.smul a.smooth,fun n => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' (a.smooth.of_le (by simp : (n:WithTop ℕ∞) ≤ ∞)),
    norm_smul,Real.norm_eq_abs]
  exact mul_le_mul h (a.bound n) (norm_nonneg _) ((abs_nonneg _).trans h)

theorem prod (c : Costed L z p) :
    Costed (fun n => max (K n) (L n)) z (fun y => (u y,p y)) := by
  let f := fun y => (u y,p y)
  have q : ContDiffAt ℝ ∞ f z := a.smooth.prodMk c.smooth
  refine ⟨q,fun n => ContinuousMultilinearMap.opNorm_le_bound
    ((a.nonneg n).trans (le_max_left ..)) (fun m => ?_)⟩
  rw [Prod.norm_def]
  apply max_le
  · let T := ContinuousLinearMap.fst ℝ F H
    change ‖(T.compContinuousMultilinearMap (iteratedFDeriv ℝ n f z)) m‖ ≤ _
    rw [← T.iteratedFDeriv_comp_left q (by simp)]
    exact ((iteratedFDeriv ℝ n u z).le_opNorm m).trans
      (mul_le_mul_of_nonneg_right ((a.bound n).trans (le_max_left ..)) (by positivity))
  · let T := ContinuousLinearMap.snd ℝ F H
    change ‖(T.compContinuousMultilinearMap (iteratedFDeriv ℝ n f z)) m‖ ≤ _
    rw [← T.iteratedFDeriv_comp_left q (by simp)]
    exact ((iteratedFDeriv ℝ n p z).le_opNorm m).trans
      (mul_le_mul_of_nonneg_right ((c.bound n).trans (le_max_right ..)) (by positivity))

include b

theorem add : Costed (fun n => K n + L n) z (fun y => u y + v y) := by
  refine ⟨a.smooth.add b.smooth,fun n => ?_⟩
  change ‖iteratedFDeriv ℝ n (u+v) z‖ ≤ _
  rw [iteratedFDeriv_add_apply (a.smooth.of_le (by simp)) (b.smooth.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (a.bound n) (b.bound n))

theorem sub : Costed (fun n => K n + L n) z (fun y => u y - v y) := by
  refine ⟨a.smooth.sub b.smooth,fun n => ?_⟩
  change ‖iteratedFDeriv ℝ n (u-v) z‖ ≤ _
  rw [iteratedFDeriv_sub_apply (a.smooth.of_le (by simp)) (b.smooth.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (a.bound n) (b.bound n))

end Costed

end KSVacuum.Perturbed.Variance.Roots
