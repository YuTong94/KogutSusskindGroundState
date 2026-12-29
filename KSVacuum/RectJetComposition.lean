import KSVacuum.RectJetBounds

/-!
# Projection to one input variable and composition with a smooth local map
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Finset
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {n r : ℕ} {C D K L : ℝ}

theorem Control.pull {f : E → F} (h : Control n f C D) (q : G →L[ℝ] E) (u : ‖q‖ ≤ 1) :
    Control n (f ∘ q) C D where
  smooth := h.smooth.comp q.contDiff
  size := h.size
  scale := h.scale
  bound i p x := by
    rw [q.iteratedFDeriv_comp_right h.smooth x (by exact_mod_cast p : (i:ℕ∞ω) ≤ n)]
    refine ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_).trans
      (h.bound i p (q x))
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => u))

theorem Control.read {f : E → F} (h : Control n f C D) {I : Type} [Fintype I] (i : I) :
    Control n (fun x : I → E => f (x i)) C D := by
  let q : (I → E) →L[ℝ] E := ContinuousLinearMap.proj i
  exact h.pull q (q.opNorm_le_bound zero_le_one
    (fun x => by rw [one_mul]; exact norm_le_pi_norm x i))

theorem Control.compose {f : E → F} {g : F → G} (h : Control n f 1 D)
    (p : ContDiff ℝ n g) (b : 0 ≤ C)
    (t : ∀ i : ℕ, i ≤ n → ∀ x : E, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C) :
    Control n (g ∘ f) (n.factorial*C) D where
  smooth := p.comp h.smooth
  size := mul_nonneg (Nat.cast_nonneg _) b
  scale := h.scale
  bound i u x := by
    refine (norm_iteratedFDeriv_comp_le p h.smooth
      (by exact_mod_cast u : (i:ℕ∞ω) ≤ n) x (fun j v => t j (v.trans u) x)
      (D := D) (fun j _ v => by simpa only [one_mul] using h.bound j (v.trans u) x)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.factorial_le u)) b) (pow_nonneg h.scale _)

end KSVacuum.Haar.Forest.Rect.Jets
