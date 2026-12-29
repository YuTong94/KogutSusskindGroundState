import KSVacuum.RootedJetSharpRows
import KSVacuum.RootedJetNested

/-!
# The physical linear map for the sharp curl and tree slot estimates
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

def responseLift (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) :
    (Edge n m l → Color) →ₗ[ℝ] (Edge N M T → ℍ) where
  toFun := P.linearLift w α A γ J B D 0 0
  map_add' Y Z := by
    funext e
    exact map_add (fderiv ℝ (P.liftLink w α A γ J B D 0 0 1 e) 0) Y Z
  map_smul' a Y := by
    funext e
    exact map_smul (fderiv ℝ (P.liftLink w α A γ J B D 0 0 1 e) 0) a Y

theorem boxMatrix_apply (α A γ J B : ℝ) (D : Responses g f c) (R : ℕ)
    (v x : Energy.Lattice) :
    boxMatrix (P.responseLift w α A γ J B D) R v x =
      P.coverBoxRow w α A γ J B D R v x := rfl

include p lγ q₁ q₂ grid hc cells bB size pA

theorem response_least :
    LeastLift P D Z (P.responseLift w α A γ J B D Z) :=
  P.least_linearLift w (absent_admissible α pA) p lγ absent_symmetric
    q₁ q₂ grid hc cells bB size Z

theorem response_bound (a : SharpEstimate P D B β) (r₀ : Uneven.Slab.Elliptic.Rate B β) :
    CurlBound k β (cost29 B β) P.parentCell (P.responseLift w α A γ J B D) := by
  have u := P.response_least w p lγ q₁ q₂ grid hc cells bB size pA
  refine ⟨by have := P.east.large; omega,cost29_nonneg r₀,compression_step P,
    fun Z => (u Z).1,?_⟩
  intro x i j δ X h b
  exact a x i j δ X _ h b (u X).1 (u X).2.1 (u X).2.2

end KSVacuum.Haar.Forest.Rect.Mesh
