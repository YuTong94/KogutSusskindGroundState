import KSVacuum.RectBulkLoss

/-!
# The finite contraction polynomial and its normalization by child volume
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
open Perturbed.Variance
variable {ρ τ D₀ L₀ : ℝ} (hρ : 0 < ρ) (ready : Ready w α A γ J B ρ z)
  (room : FitsWindow n m l (marginDepth w α A γ J B z))
  (curv : Round V (threshold ρ (k*z)))

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth

def bulkCoefficient (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (j : ℕ) :=
  let U := P.bulkInputs w α A γ J B D G V
  ∑ t ∈ range (j+1), coeff U t (j-t) 0

def leadingValue (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) :=
  P.classical w D G 1 V (P.saddle w α A γ J B D G 1 V)

def cubicValue (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (z : ℝ) :=
  ∑ j ∈ range 4, z^j * P.bulkCoefficient w α A γ J B D G V j

def approximant (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (z : ℝ) :=
  P.leadingValue w α A γ J B D G V / z -
    Fintype.card P.Scalar / 2 * log (2*π*z) + P.cubicValue w α A γ J B D G V z

theorem polynomial_value :
    polynomial (P.bulkInputs w α A γ J B D G V) z = P.cubicValue w α A γ J B D G V z :=
  polynomial_eq ..

theorem volume_count : Fintype.card P.Scalar ≤ 6*Fintype.card (Vert N M T) := by
  rw [P.scalar_count]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem BulkBound.per_site {Z : ℝ}
    (a : P.BulkBound w α A γ J B ρ z D G V (Fintype.card P.Scalar*D₀) Z)
    (hz : 0 < z) (r : 0 < chargeWidth w α A γ J B ρ) :
    |-log Z - P.approximant w α A γ J B D G V z| ≤
      siteCost D₀ (chargeWidth w α A γ J B ρ) * Fintype.card (Vert N M T) * z^4 := by
  have y := a.2.trans (volume_loss r hz P.volume_count)
  rw [gaussian_log hz,P.polynomial_value V w] at y
  exact y

end KSVacuum.Haar.Forest.Rect.Mesh
