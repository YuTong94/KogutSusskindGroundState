import KSVacuum.RectLiftPoint

/-!
# Uniform control of the joint stationary graph in the parent chart
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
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
variable {X₀ : Edge n m l → Color}
variable (strict : δ < curvatureLimit w α A γ J B)
variable (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
open Linearized
open Jets
variable (f₀ : Edge N M T) (X₁ : Edge n m l → Color)

def graphRate (w : Window k) (α A γ J B : ℝ) (r : ℕ) :=
  max 1 (capCost r (minimizerCost w α A γ J B))

include s₀ p lγ cells bB b₀ size sδ hX t q₁ q₂ grid hc hσ

theorem raised_core :
    ‖P.saddle w α A γ J B D G σ (shiftedParent V X₀)‖ ≤ w.core :=
  P.saddle_core (shiftedParent V X₀) w s₀ p lγ t hσ q₁ q₂ grid hc cells bB
    (chart_admission V w bB b₀ sδ hX).self_of_nhds size le_rfl

theorem stationary_graph (r : ℕ) :
    At r X₀ (Coordinates.graph (freeRadius w α A γ J B) (fun X => P.classical w D G σ (shiftedParent V X))) 1 (graphRate w α A γ J B r) := by
  have e := P.classical_control V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size sδ hX
  have q : ‖X₀‖ ≤ 1 := hX.trans ((chartRadius_lt ..).le.trans (min_le_left _ _))
  have h := P.raised_core V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size sδ hX
  refine ⟨contDiffAt_id.prodMk (e.smooth.1 r),zero_le_one,
    zero_le_one.trans (le_max_left _ _),fun j hj => ?_⟩
  rw [one_mul]
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,Coordinates.graph,Prod.norm_def]
    exact max_le q (h.trans (min_le_left _ _))
  | succ i =>
    have b : minimizerCost w α A γ J B (i+1) ≤ capCost r (minimizerCost w α A γ J B) :=
      (le_abs_self _).trans (single_le_sum (f := fun i => |minimizerCost w α A γ J B i|)
        (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega)))
    exact (e.graph_bound _ (by omega)).trans
      ((b.trans (le_max_right _ _)).trans (le_self_pow₀ (le_max_left _ _) (by omega)))

end KSVacuum.Haar.Forest.Rect.Mesh
