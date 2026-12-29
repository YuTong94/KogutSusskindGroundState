import KSVacuum.RectHomotopyBill
import KSVacuum.RectLiftMinimum
import KSVacuum.RectBlockLeast

/-!
# Quadratic coefficient at each original root and at each parent cell
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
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
open Jets
variable {ε C C₀ D₀ : ℝ}

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
open MinimumPath
open Linearized
variable (Z : Edge n m l → Color) (h : ℝ)

def childQuadratic (D : Responses g f c) (L : Edge N M T → ℍ) (x : Vert N M T) :=
  ∑ a, D.value (root x) (lifted L a)

def parentQuadratic (D : Responses g f c) (L : Edge N M T → ℍ) :=
  P.gather (childQuadratic D L)

theorem parentQuadratic_sum (D : Responses g f c) (L : Edge N M T → ℍ) :
    ∑ v, P.parentQuadratic D L v = leading D L := by
  rw [parentQuadratic,P.gather_sum]
  exact Finset.sum_comm

include s₀ p lγ cells bB size t q₁ q₂ grid hc

theorem least_linearLift :
    LeastLift P D Z (P.linearLift w α A γ J B D G 0 Z) := by
  have h := P.stationary_tangent w s₀ p lγ t (σ := 0) (by norm_num)
    q₁ q₂ grid hc cells bB size (exponential_tangent Z)
  rw [colourField_imaginary] at h
  exact ⟨h.real_zero,P.linearLift_constraint w s₀ p lγ t (by norm_num) q₁ q₂ grid hc cells bB size Z,
    fun _ hy he => P.linearLift_minimum w s₀ p lγ t (by norm_num) q₁ q₂ grid hc cells bB size Z hy he⟩

theorem child_quadratic :
    Tendsto (fun h : ℝ => h⁻¹^2 * P.childValue w α A γ J B D G (exponential Z h) x)
      (𝓝[≠] 0) (𝓝 (childQuadratic D (P.linearLift w α A γ J B D G 0 Z) x)) := by
  have a := P.stationary_tangent w s₀ p lγ t (σ := 0) (by norm_num)
    q₁ q₂ grid hc cells bB size (exponential_tangent Z)
  rw [colourField_imaginary] at a
  have v := (tendsto_finsetSum univ (fun i _ => TreeChart.quadratic a (root x) i cells lγ)).add
    (P.path_remainder x w s₀ p lγ t q₁ q₂ grid hc cells bB size Z)
  rw [add_zero] at v
  simpa only [childValue,childQuadratic,mul_add,Finset.mul_sum] using v

theorem parent_quadratic :
    Tendsto (fun h : ℝ => h⁻¹^2 * P.parentValue w α A γ J B D G (exponential Z h) v)
      (𝓝[≠] 0) (𝓝 (P.parentQuadratic D (P.linearLift w α A γ J B D G 0 Z) v)) := by
  simp only [parentValue,parentQuadratic,gather,Finset.mul_sum]
  exact tendsto_finsetSum _ (fun x _ => P.child_quadratic x w s₀ p lγ t q₁ q₂ grid hc cells bB size Z)

end KSVacuum.Haar.Forest.Rect.Mesh
