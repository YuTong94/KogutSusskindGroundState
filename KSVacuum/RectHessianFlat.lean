import KSVacuum.RectHessianForms

/-!
# Symmetric matrices with a common positive lower bound at the trivial field
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c B α γ J K C σ z R : ℝ}
  {D : Responses g f c} {H : Entries} (s : Series.Admissible H α C) (p : 0 < α)
  (a : Assignment D γ J K) (lγ : 0 < γ) (w : Window k)
  {V : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  (b : Curvature V w.parent) (h : P.bundle u ∈ coords w.free P.Residual)
variable {X Y : ℕ} {β : ℝ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
include s p lγ cells

theorem flat_force (σ : ℝ) : force (P.classical w D H σ 1) 0 = 0 := by
  have e := (smooth_classical s p P w σ cells lγ 1).differentiableAt (by norm_num)
  have t := e.hasFDerivAt.comp (f := P.bundle) 0 P.bundle.hasFDerivAt
  rw [gradient_zero s p P w σ cells lγ] at t
  ext i
  rw [Coordinates.force,classical,t.fderiv]
  rfl

include q₁ q₂ grid hc bB in
theorem flat_lower (σ : ℝ) :
    Lower (matrix (P.classical w D H σ 1) 0) (2 * Linearized.gapConstant k B) := by
  intro Z
  rw [matrix_form,← iteratedFDeriv_two_apply (m := fun _ => Z)]
  have e := smooth_classical s p P w σ cells lγ 2
  rw [classical,Jets.compose_right P.bundle (n := 2) (by simpa using e),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero,iteratedFDeriv_two_apply,
    ← P.bundle_mass]
  exact hessian_gap s p q₁ q₂ grid hc P w (P.bundle Z) σ cells bB lγ

end KSVacuum.Haar.Forest.Rect.Mesh
