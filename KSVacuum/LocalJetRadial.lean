import KSVacuum.LocalJetAffine

/-!
# Spatial derivatives of the actual averaged Hessian in the quadratic coordinates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {R : ℝ} {u : I → ℝ}

theorem radial_inside (b : ‖u‖ ≤ R/2) (a : x ∈ ball 0 (R/2))
    {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) : u + t • x ∈ closedBall 0 R := by
  have m := ball_subset_closedBall a
  apply in_cube b
  exact (convex_closedBall (0 : I → ℝ) (R/2)).smul_mem_of_zero_mem
    (mem_closedBall_self (le_trans (norm_nonneg _) b)) m h

theorem radial_local (b : ‖u‖ ≤ R/2) (a : x ∈ ball 0 (R/2))
    (h : ∀ z ∈ closedBall 0 R, Spatial G α (n+2) B z f) :
    MatrixTest G (α/2) n (2*B) x (radial (fun z => matrix f (u+z))) := by
  apply MatrixTest.integrate (F := weighted fun z => matrix f (u+z)) isOpen_ball a
  · intro i j z hz t ht
    have q := matrix_smooth (h _ (radial_inside b hz ht)).smooth i j
    have v : ContDiffAt ℝ ∞ (fun y : (I → ℝ) × ℝ => weight y.2) (z,t) := by
      unfold weight
      fun_prop
    exact v.mul (q.comp (f := fun y : (I → ℝ) × ℝ => u + y.2 • y.1) (z,t) (by fun_prop))
  intro t ht i j
  have q := (h _ (radial_inside b a ht)).hessian i j
  have l : |weight t| ≤ 2 := by
    rw [weight,abs_le]
    constructor <;> linarith [ht.1,ht.2]
  apply ((q.affine (by rw [abs_of_nonneg ht.1]; exact ht.2)).scale (weight t)).weaken
    le_rfl le_rfl
  rw [mul_assoc 2]
  exact mul_le_mul_of_nonneg_right l q.pos

theorem averaged_local (b : ‖point R f‖ ≤ R/2) (a : x ∈ ball 0 (R/2))
    (h : ∀ z ∈ closedBall 0 R, Spatial G α (n+2) B z f) :
    MatrixTest G (α/2) n (2*B) x (averaged R f) :=
  radial_local b a h

end KSVacuum.Hessian.Coordinates
