import KSVacuum.RectLiftPair

/-!
# The linear term of a stationary plaquette is the minimizing circulation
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
variable (a b' : Fin 3) (d₀ : Edge N M T)

theorem pair_estimate {u v c d : ℍ} (hu : ‖u - 1 - c‖ ≤ ε) (hv : ‖v - 1 - d‖ ≤ ε) :
    ‖u - v‖ ≤ ‖c - d‖ + 2 * ε := by
  rw [show u-v = c-d + ((u-1-c)-(v-1-d)) by abel,two_mul]
  exact (norm_add_le ..).trans
    (add_le_add le_rfl ((norm_sub_le ..).trans (add_le_add hu hv)))

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ hX

theorem face_remainder :
    Folding.face (P.saddleField w α A γ J B D G σ (shiftedParent 1 X₀)) x a b' ≤
      ‖curl x a b' (P.linearLift w α A γ J B D G σ X₀)‖ + 2 * (liftError w α A γ J B * ‖X₀‖ * ‖X₀‖) := by
  rw [Folding.face,dist_repr,map_mul,map_mul,curl]
  exact pair_estimate
    (P.pair_remainder w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size hX (x,a) (x+step a,b'))
    (P.pair_remainder w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size hX (x,b') (x+step b',a))

end KSVacuum.Haar.Forest.Rect.Mesh
