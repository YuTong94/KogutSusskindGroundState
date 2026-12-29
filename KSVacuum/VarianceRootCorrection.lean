import KSVacuum.VarianceRootCurve

/-!
# Smoothness and decay of the logarithmic correction with every diagonal retained
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {x : I → ℝ} {k n : ℕ}
  {G : Hessian.Grid I} {Q : (I → ℝ) → Mat I} {P D : Mat I}
  {F Y : (I → ℝ) → I → ℝ} {α β B C V c M L R t : ℝ}
variable {H K : (I → ℝ) → Mat I} (geo : G.Growth V k) (v : 0 ≤ V)
  (e : 0 < α) (b : 0 ≤ B) (l : 0 ≤ L)
variable (a : ∀ y ∈ ball 0 R, MatrixTest G (α/2) n B y H)
  (d : ∀ y ∈ ball 0 R, MatrixTest G (α/2) n B y K)
  (q : ∀ y ∈ ball 0 R, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ z, ‖z‖ ≤ L * ‖blend (H y) (K y) t *ᵥ z‖)
include a d q

theorem curve_joint (i j : I) :
    Joint (ball 0 R) (fun y t => traceCurve (H y) (K y) t i j) := by
  intro y hy t ht
  have u (r s : I) : ContDiffAt ℝ ∞ (fun z : (I → ℝ) × ℝ => H z.1 r s) (y,t) :=
    (a y hy r s).smooth.comp (y,t) contDiffAt_fst
  have w (r s : I) : ContDiffAt ℝ ∞ (fun z : (I → ℝ) × ℝ => K z.1 r s) (y,t) :=
    (d y hy r s).smooth.comp (y,t) contDiffAt_fst
  have v (r s : I) :
      ContDiffAt ℝ ∞ (fun z : (I → ℝ) × ℝ => blend (H z.1) (K z.1) z.2 r s) (y,t) := by
    simp only [blend,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact ((contDiffAt_const.sub contDiffAt_snd).mul (u r s)).add (contDiffAt_snd.mul (w r s))
  change ContDiffAt ℝ ∞ (fun z : (I → ℝ) × ℝ => traceCurve (H z.1) (K z.1) z.2 i j) (y,t)
  simp only [traceCurve,Matrix.mul_apply,Matrix.sub_apply]
  exact ContDiffAt.sum fun r _ =>
    (inverse_entry_smooth (Q := fun z : (I → ℝ) × ℝ => blend (H z.1) (K z.1) z.2) v
      (unit_of_lower (q y hy t ht)) i r).mul ((w r j).sub (u r j))

include geo v e b l in
theorem correction_test (hx : x ∈ ball 0 R) :
    MatrixTest G (jacInvRate V α B L k n / 8) n (curveCost V α B L k n) x
      (fun y => logCorrection (H y) (K y)) := by
  apply MatrixTest.integrate (F := fun y => traceCurve (H y) (K y)) isOpen_ball hx
    (curve_joint a d q)
  intro t ht
  exact curve_test geo v e b l (a x hx) (d x hx) ht (q x hx t ht)

end KSVacuum.Perturbed.Variance.Roots
