import KSVacuum.VarianceRootLabelledClassical
import KSVacuum.VarianceRootLabelledPartial

/-!
# Inserting parent and free coordinates into the actual stationary equation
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

def mixedForce (w : Window k) (D : Responses g f c) (G : Entries)
    (σ : ℝ) (y : P.MixedAxis → ℝ) :=
  force (P.classical w D G σ (shiftedParent 1 (P.mixParent y))) (P.mixFree y)

def mixedHessian (w : Window k) (D : Responses g f c) (G : Entries)
    (σ : ℝ) (y : P.MixedAxis → ℝ) :=
  matrix (P.classical w D G σ (shiftedParent 1 (P.mixParent y))) (P.mixFree y)

theorem mixedClassical_slice (σ : ℝ) (y : P.MixedAxis → ℝ) :
    (fun z => P.mixedClassical w D G σ (Sum.elim z (y ∘ Sum.inr))) =
      P.classical w D G σ (shiftedParent 1 (P.mixParent y)) := rfl

theorem mixedForce_slice (σ : ℝ) (y : P.MixedAxis → ℝ) :
    (fun z => P.mixedForce w D G σ (Sum.elim z (y ∘ Sum.inr))) =
      force (P.classical w D G σ (shiftedParent 1 (P.mixParent y))) := rfl

include s₀ p a₀ lγ hσ

theorem mixedClassical_smooth : ContDiffAt ℝ ∞ (P.mixedClassical w D G σ) 0 := by
  rw [P.mixedClassical_eq w a₀ lγ]
  exact ContDiffAt.sum fun x _ => (P.mixedClassicalRoot_labelled x w s₀ p a₀ lγ hσ 0).smooth

theorem mixedForce_labelled (r : ℕ) :
    Positioned (Grid.torus n m l) P.mixSite P.location (6*min α γ) r
      (flatForcePrice w α A γ J r) 0 (P.mixedForce w D G σ) := by
  intro i
  apply (P.mixedClassical_gradient w s₀ p a₀ lγ hσ r i).congr
  exact (free_slice_germ (P.mixedClassical_smooth w s₀ p a₀ lγ hσ) i).symm

theorem mixedForce_jacobian :
    jacobianOn Sum.inl (P.mixedForce w D G σ) 0 =
      matrix (P.classical w D G σ 1) 0 := by
  have y := P.mixedForce_labelled w s₀ p a₀ lγ hσ 0
  rw [jacobian_slice (y.smooth.differentiableAt (by simp)),P.mixedForce_slice,map_zero,shifted_zero]
  exact jacD_force (P.classical_smooth s₀ p a₀ lγ w (trivial_regular w)
    (P.in_cube w (u := 0) (by simpa using w.core_pos.le)) σ 2)

end KSVacuum.Haar.Forest.Rect.Mesh
