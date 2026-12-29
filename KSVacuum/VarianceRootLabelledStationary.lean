import KSVacuum.VarianceRootLabelledForce
import KSVacuum.VarianceRootLabelledImplicit
import KSVacuum.RectLiftGraph

/-!
# The physical classical saddle solves the scalar mixed graph equation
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

def scalarSaddle (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (σ : ℝ) (y : Label n m l → ℝ) :=
  P.saddle w α A γ J B D G σ (shiftedParent 1 (bundleParent n m l y))

include bB in
theorem bundleParent_near :
    ∀ᶠ y in 𝓝 0, Curvature (shiftedParent 1 (bundleParent n m l y))
      (curvatureLimit w α A γ J B) := by
  have adm := chart_admission 1 w bB (trivial n m l)
    (half_pos (curvatureLimit_pos bB w α A γ J)).le (X₀ := 0)
    (by rw [norm_zero]; exact (chartRadius_pos bB w α A γ J).le)
  have t := (bundleParent n m l).continuous.tendsto 0
  rw [map_zero] at t
  exact t.eventually adm

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ

theorem scalarSaddle_zero : P.scalarSaddle w α A γ J B D G σ 0 = 0 := by
  rw [scalarSaddle,map_zero,shifted_zero]
  exact P.saddle_zero w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size

theorem scalarSaddle_smooth :
    ContDiffAt ℝ ∞ (P.scalarSaddle w α A γ J B D G σ) 0 := by
  have u := P.classical_control 1 w s₀ p lγ t hσ q₁ q₂ grid hc cells bB
    (trivial n m l) size (half_pos (curvatureLimit_pos bB w α A γ J)).le
    (X₀ := 0) (by rw [norm_zero]; exact (chartRadius_pos bB w α A γ J).le)
  apply ContDiffAt.comp (f := bundleParent n m l)
    (g := fun X => P.saddle w α A γ J B D G σ (shiftedParent 1 X)) 0
  · rw [map_zero]
    exact contDiffAt_infty.mpr (fun r => u.smooth.1 r)
  exact (bundleParent n m l).contDiff.contDiffAt

theorem scalarSaddle_equation :
    P.mixedForce w D G σ ∘ graphField (P.scalarSaddle w α A γ J B D G σ) =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [bundleParent_near (n := n) (m := m) (l := l) (α := α) (A := A) (γ := γ)
    (J := J) w bB] with y hy
  exact (P.classical_well _ w s₀ p lγ t hσ q₁ q₂ grid hc cells bB hy size le_rfl).stationary

end KSVacuum.Haar.Forest.Rect.Mesh
