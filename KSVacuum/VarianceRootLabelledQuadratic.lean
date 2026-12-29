import KSVacuum.VarianceRootLabelledClassical
import KSVacuum.RectHessianFamily

/-!
# The flat Hessian is exactly independent of every higher interaction
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)
open TreeChart TreeChart.Series Hessian.Coordinates Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J K σ A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (a₀ : Assignment D γ J K) (lγ : 0 < γ) (t : ClassicalSymmetry G) (b : Curvature V w.parent)
  (u : P.Scalar → ℝ)
variable (hσ : |σ| ≤ 1) {L R ε : ℝ}
  (T₀ : P.Scalar → Vert n m l → GroupQ) (e₀ : 0 ≤ ε)
variable {B β z E : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ) (i : P.Scalar)
variable (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
open Real
open Perturbed.Variance
open Perturbed.Variance.Roots
variable {F : Entries} {o : ℕ}
open Jets
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth

theorem mixed_second_ext {I : Type} [Fintype I] {f g : (I → ℝ) → ℝ}
    (a : ContDiffAt ℝ 2 f 0) (b : ContDiffAt ℝ 2 g 0)
    (h : ∀ z, fderiv ℝ (fderiv ℝ f) 0 z z = fderiv ℝ (fderiv ℝ g) 0 z z) :
    matrix f 0 = matrix g 0 := by
  ext i j
  have t := h (axis j + axis i)
  have add (a b : (I → ℝ) →L[ℝ] ℝ) (u : I → ℝ) : (a+b) u = a u + b u := rfl
  simp only [map_add,add] at t
  change fderiv ℝ (fderiv ℝ f) 0 (axis j) (axis i) =
    fderiv ℝ (fderiv ℝ g) 0 (axis j) (axis i)
  linarith only [t,h (axis j),h (axis i),a.isSymmSndFDerivAt (by simp) (axis i) (axis j),
    b.isSymmSndFDerivAt (by simp) (axis i) (axis j)]

include s₀ p lγ cells

theorem flat_second_smooth (σ : ℝ) : ContDiffAt ℝ 2 (P.classical w D G σ 1) 0 := by
  apply ContDiffAt.comp (f := P.bundle) (g := fiberEnergy P w D G σ 1) 0
  · simpa using smooth_classical s₀ p P w σ cells lγ 2
  exact P.bundle.contDiff.contDiffAt

include q₁ q₂ grid hc bB

theorem flat_second (σ : ℝ) (u : P.Scalar → ℝ) :
    fderiv ℝ (fderiv ℝ (P.classical w D G σ 1)) 0 u u =
      2 * leading D (Linearized.velocity P w (P.bundle u)) := by
  have e := smooth_classical s₀ p P w σ cells lγ 2
  rw [← iteratedFDeriv_two_apply (m := fun _ => u),classical,
    Jets.compose_right P.bundle (n := 2) (by simpa using e),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero,iteratedFDeriv_two_apply]
  exact hessian_identity s₀ p q₁ q₂ grid hc P w (P.bundle u) σ cells bB lγ

theorem flat_matrix_independent (σ : ℝ) :
    matrix (P.classical w D G σ 1) 0 =
      matrix (fun y => term (tensor D) (P.fields w 1 (P.bundle y))) 0 := by
  have a : P.classical w D G 0 1 = fun y => term (tensor D) (P.fields w 1 (P.bundle y)) := by
    funext y
    rw [tensor_term cells lγ]
    simp [classical,fiberEnergy,classicalEnergy]
  rw [← a]
  apply mixed_second_ext (P.flat_second_smooth w s₀ p lγ cells σ)
    (P.flat_second_smooth w s₀ p lγ cells 0)
  intro u
  exact (P.flat_second w s₀ p lγ q₁ q₂ grid hc cells bB σ u).trans
    (P.flat_second w s₀ p lγ q₁ q₂ grid hc cells bB 0 u).symm

end KSVacuum.Haar.Forest.Rect.Mesh
