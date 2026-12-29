import KSVacuum.VarianceRootCellTest
import KSVacuum.RectHomotopyCells

/-!
# Exact gathering of all orders, including the classical homotopy and Gaussian normalization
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

def parentGaussian (z : ℝ) (v : Vert n m l) :=
  ∑ _i ∈ univ.filter (fun i => P.location i = v), log (2*π*z) / 2

theorem parent_gaussian (z : ℝ) :
    Fintype.card P.Scalar / 2 * log (2*π*z) = ∑ v, P.parentGaussian z v := by
  unfold parentGaussian
  rw [sum_fiberwise univ P.location (fun _ => log (2*π*z)/2),sum_const,card_univ,nsmul_eq_mul]
  ring

def parentExpansion (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (z : ℝ) (v : Vert n m l) :=
  P.parentValue w α A γ J B D G V v / z - P.parentGaussian z v +
    P.parentCubic w α A γ J B D G V z v

def ParentExpansion (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) : Prop :=
  P.BulkRoots w α A γ J B D G V ∧
    P.leadingValue w α A γ J B D G V = ∑ v, P.parentValue w α A γ J B D G V v

include s₀ p lγ cells bB b₀ small q₁ q₂ t grid hc size in
theorem parent_expansion : P.ParentExpansion w α A γ J B D G V :=
  ⟨P.physical_split V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small,
    P.parent_value V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small⟩

namespace ParentExpansion
variable {P V w} (a : P.ParentExpansion w α A γ J B D G V)
include a

theorem total (z : ℝ) :
    P.approximant w α A γ J B D G V z = ∑ v, P.parentExpansion w α A γ J B D G V z v := by
  unfold approximant parentExpansion
  rw [sum_add_distrib,sum_sub_distrib,← sum_div,a.2,P.parent_gaussian,a.1.parent_cubic]

end ParentExpansion

end KSVacuum.Haar.Forest.Rect.Mesh
