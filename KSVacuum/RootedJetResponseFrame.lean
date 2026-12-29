import KSVacuum.RootedJetTowerFrame
import KSVacuum.RootedJetGradient

/-!
# Gradient compatibility and bounded single-slot responses for all copies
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
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
variable {j : ℕ} {F : Coefficient r} {R₀ : Energy.Lattice → Series.Slot → Series.Slot → ℝ}
  (pA : 0 ≤ A) (symm : SlotSymmetry G) (gs : LowerSymmetry G)
  (per : RepeatingOutputs N M T G)
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
open Linearized Uneven.Slab.Elliptic
open PeriodicGrid
variable (Z : Edge n m l → Color)

include p lγ q₁ q₂ grid hc cells bB size pA

theorem responseTower_gauge :
    (P.responseTower w p lγ q₁ q₂ grid hc cells bB size pA).Gauge :=
  fun j => (P.replica j).response_gradient w p lγ (repeat_period q₁ _) (repeat_period q₂ _)
    grid hc cells bB ((P.replica_tiling j).parent.fits size) pA

theorem responseTower_directions :
    (P.responseTower w p lγ q₁ q₂ grid hc cells bB size pA).Directions |stationaryRate w α A γ J B 1| :=
  fun j v a => (P.replica j).direction_lift w p lγ (repeat_period q₁ _) (repeat_period q₂ _)
    grid hc cells bB ((P.replica_tiling j).parent.fits size) j pA v a

end KSVacuum.Haar.Forest.Rect.Mesh
