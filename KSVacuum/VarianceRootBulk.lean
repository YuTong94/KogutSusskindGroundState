import KSVacuum.VarianceRootPull
import KSVacuum.VarianceRootLower
import KSVacuum.RectBulkPolynomial

/-!
# The rooted transformed coefficients in the physical rectangular window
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
open Perturbed.Variance.Roots

abbrev BulkRoot := P.RawRoot ⊕ P.Residual

def bulkRootInputs (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) : P.BulkRoot → Fields P.Scalar :=
  Perturbed.Variance.Roots.pull (multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
    (freeRadius w α A γ J B) 3 (P.classical w D G 1 V) (P.rawTerm w G V)

def bulkRootCoefficient (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (t : P.BulkRoot) (j : ℕ) :=
  Perturbed.Variance.Roots.part (P.bulkInputs w α A γ J B D G V) (P.bulkRootInputs w α A γ J B D G V t) j 0

def bulkRootValue (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (t : P.BulkRoot) (z : ℝ) :=
  Perturbed.Variance.Roots.contribution (P.bulkInputs w α A γ J B D G V) (P.bulkRootInputs w α A γ J B D G V t) z

def bulkRootLabel : P.BulkRoot → P.Scalar := Perturbed.Variance.Roots.place P.rawLabel

def BulkSplit (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) :=
  Split (Perturbed.Radial.pin (sampleClip w α A γ J B)) (P.bulkInputs w α A γ J B D G V)
    (P.bulkRootInputs w α A γ J B D G V)

variable (hs : P.BulkSplit w α A γ J B D G V)
include hs

theorem BulkSplit.coefficients (j : ℕ) :
    P.bulkCoefficient w α A γ J B D G V j = ∑ t, P.bulkRootCoefficient w α A γ J B D G V t j :=
  Split.diagonal hs j 0

theorem BulkSplit.values (z : ℝ) :
    P.cubicValue w α A γ J B D G V z = ∑ t, P.bulkRootValue w α A γ J B D G V t z := by
  rw [← P.polynomial_value V w]
  exact Split.polynomial_sum hs z

end KSVacuum.Haar.Forest.Rect.Mesh
