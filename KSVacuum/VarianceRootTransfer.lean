import KSVacuum.VarianceRootDirect
import KSVacuum.RectBranchNeighborhood

/-!
# Transfer of the first changed row and its parent Taylor derivatives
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

def parentProfile (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (o : ℕ) (v : Vert n m l)
    (X : Edge n m l → Color) :=
  P.parentCoefficient w α A γ J B D G (shiftedParent V X) o v

def directProfile (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G H : Entries) (V : Edge n m l → GroupQ) (o : ℕ) (v : Vert n m l)
    (X : Edge n m l → Color) :=
  P.directCell w α A γ J B D G H (shiftedParent V X) o v

variable (a : RowsThrough o G F) (ho : o ≤ 3) (strict : δ < curvatureLimit w α A γ J B)
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth

include a

theorem profile_congr (α A γ J B : ℝ) (D : Responses g f c) {j : ℕ} (hj : j < o) :
    P.parentProfile w α A γ J B D G V j v = P.parentProfile w α A γ J B D F V j v := by
  funext Y
  unfold parentProfile parentCoefficient cellField
  exact sum_congr rfl fun b _ =>
    congrFun (P.root_field_congr (shiftedParent V Y) w a α A γ J B D b hj) 0

include s₀ p lγ cells bB size t q₁ q₂ grid hc ho

include b₀ strict in
theorem profile_germ :
    P.parentProfile w α A γ J B D G V o v - P.parentProfile w α A γ J B D F V o v =ᶠ[𝓝 0]
      P.directProfile w α A γ J B D G G V o v - P.directProfile w α A γ J B D G F V o v := by
  filter_upwards [shifted_eventually V b₀ strict] with Y h
  exact P.parent_row_difference v (shiftedParent V Y) w s₀ p lγ t q₁ q₂ grid hc cells bB
    h size le_rfl a ho

include b₀ strict in
theorem profile_jet (r : ℕ) :
    iteratedFDeriv ℝ r (P.parentProfile w α A γ J B D G V o v -
      P.parentProfile w α A γ J B D F V o v) 0 =
    iteratedFDeriv ℝ r (P.directProfile w α A γ J B D G G V o v -
      P.directProfile w α A γ J B D G F V o v) 0 :=
  ((P.profile_germ v V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size a ho strict).iteratedFDeriv
    ℝ r).eq_of_nhds

theorem identity_row_jet (r : ℕ) :
    iteratedFDeriv ℝ r (P.parentProfile w α A γ J B D G 1 o v -
      P.parentProfile w α A γ J B D F 1 o v) 0 =
    iteratedFDeriv ℝ r (P.directProfile w α A γ J B D G G 1 o v -
      P.directProfile w α A γ J B D G F 1 o v) 0 :=
  P.profile_jet v 1 w s₀ p lγ t q₁ q₂ grid hc cells bB (trivial n m l) size a ho
    (curvatureLimit_pos bB w α A γ J) r

end KSVacuum.Haar.Forest.Rect.Mesh
