import KSVacuum.MorseWell

/-!
# From individual first derivatives to the variation used in the regular comparison
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {α c M a b L V B R : ℝ} {k : ℕ}
  {G : Grid I} {Q : (I → ℝ) → Mat I} {E A W : (I → ℝ) → ℝ} {r : ℕ∞}
variable {x u : I → ℝ}
open Perturbed Coordinates

omit [DecidableEq I] in
theorem variation_of_axes {S : Set (I → ℝ)} (v : Convex ℝ S) (p : 0 ≤ B)
    (d : ∀ x ∈ S, DifferentiableAt ℝ W x)
    (b : ∀ x ∈ S, ∀ i, |Coordinates.force W x i| ≤ B) :
    Perturbed.Variation S B W := by
  refine ⟨p,?_⟩
  intro x hx y hy
  let g := fun t : ℝ => y + t • (x-y)
  have e (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : g t ∈ S := by
    rw [show g t = (1-t) • y + t • x by dsimp [g]; module]
    exact v hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have r (t : ℝ) : HasDerivAt g (x-y) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x-y)).const_add y
  have a : ‖(W ∘ g) 1 - (W ∘ g) 0‖ ≤ B*sumDist x y := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := fun t => fderiv ℝ W (g t) (x-y))
    · exact fun t ht => ((d _ (e t ht)).hasFDerivAt.comp_hasDerivAt t (r t)).hasDerivWithinAt
    intro t ht
    rw [← linear_sum,Real.norm_eq_abs,sumDist,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul,Pi.sub_apply,Real.dist_eq]
    exact mul_le_mul_of_nonneg_right (b _ (e t ⟨ht.1,ht.2.le⟩) i) (abs_nonneg _)
  simp only [g,Function.comp_apply,one_smul,zero_smul,add_zero,add_sub_cancel,
    Real.norm_eq_abs] at a
  linarith [(le_abs_self _).trans a]

omit [DecidableEq I] in
theorem variation_compact (h : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ W x) :
    ∃ B, Perturbed.Variation (closedBall 0 R) B W := by
  have d : ContinuousOn (fderiv ℝ W) (closedBall 0 R) := fun x hx =>
    ((h x hx).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨D,r⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn d
  refine ⟨|D|,variation_of_axes (convex_closedBall _ _) (abs_nonneg _) (fun x hx =>
    (h _ hx).differentiableAt (by simp)) ?_⟩
  intro x hx i
  rw [Coordinates.force,← Real.norm_eq_abs]
  exact ((fderiv ℝ W x).le_of_opNorm_le_of_le (r x hx) (axis_norm i)).trans
    (by rw [mul_one]; exact le_abs_self _)

end KSVacuum.Hessian
