import KSVacuum.RectLiftGraph

/-!
# All stationary child links as smooth functions of the parent increments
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

def liftLink (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries) (σ : ℝ)
    (V : Edge n m l → GroupQ) (e : Edge N M T) (X : Edge n m l → Color) :=
  reprQ (P.saddleField w α A γ J B D G σ (shiftedParent V X) e)

def stationaryRate (w : Window k) (α A γ J B : ℝ) (r : ℕ) :=
  max 1 (r.factorial * (max 1 (rate k r (jetConstant w r)))^r) * graphRate w α A γ J B r

include s₀ p lγ cells bB b₀ size sδ hX t q₁ q₂ grid hc hσ

theorem stationary_fields (e : Edge N M T) (r : ℕ) :
    At r X₀ (P.liftLink w α A γ J B D G σ V e) 1 (stationaryRate w α A γ J B r) := by
  let y := P.saddle w α A γ J B D G σ (shiftedParent V X₀)
  let f (z : P.Joint) := reprQ (P.fields w (shiftedParent V z.1) (P.bundle z.2) e)
  let C := rate k r (jetConstant w r)
  have b₂ := P.stationary_graph V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size sδ hX r
  have j : At r (X₀,y) f 1 C :=
    P.joint_fields w (jetBound w r) (b₀.mono (parent_half w sδ))
      (P.raised_core V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size sδ hX) (hX.trans (chartRadius_lt ..).le) e
  have k₀ : ∀ i, i ≤ r → ‖iteratedFDeriv ℝ i f (X₀,y)‖ ≤ (max 1 C)^r := by
    intro i h
    refine (j.bound i h).trans ?_
    rw [one_mul]
    exact (pow_le_pow_left₀ j.scale (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) h)
  exact (b₂.compose (g := f) j.smooth (by positivity) k₀).unit (repr_unit _).le

end KSVacuum.Haar.Forest.Rect.Mesh
