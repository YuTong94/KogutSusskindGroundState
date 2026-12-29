import KSVacuum.RectBulkSmooth

/-!
# Stationary sample size, polynomial inputs and constants for both restrictions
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

def cubeRadius (w : Window k) (α A γ J B : ℝ) :=
  sampleRadius (multiplicity k*8) (2*min α γ)
    (Linearized.gapConstant k B) (rowCost w α A γ J) (freeRadius w α A γ J B)
    (variationBound w α A γ J) 3 / 2

def tubeWidth (w : Window k) (ρ : ℝ) := ballSlope w / 2 * ρ

def chargeWidth (w : Window k) (α A γ J B ρ : ℝ) :=
  innerWidth (multiplicity k*8) (2*min α γ)
    (Linearized.gapConstant k B) (rowCost w α A γ J) (tubeWidth w ρ) 3

def bulkInputs (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) :=
  inputs (I := P.Residual) (multiplicity k*8) (2*min α γ)
    (Linearized.gapConstant k B) (rowCost w α A γ J)
    (freeRadius w α A γ J B) 3 (P.classical w D G 1 V) (P.lowerTerms G V w)

def ControlledPrices (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (L₀ D₀ : ℝ) :=
  GradientPrice (P.bulkInputs w α A γ J B D G V) L₀ ∧
    Price (P.bulkInputs w α A γ J B D G V) D₀

theorem tubeWidth_pos (hρ : 0 < ρ) (w : Window k) : 0 < tubeWidth w ρ :=
  mul_pos (half_pos (ballSlope_pos w)) hρ

theorem tubeWidth_eq (w : Window k) (ρ z : ℝ) :
    Perturbed.width (tubeWidth w ρ) z = ballSlope w/2 * threshold ρ z := by
  rw [Perturbed.width,tubeWidth,threshold,Weak.η,mul_assoc]

include s₀ p lγ cells b₀ small

theorem polynomial_regularity :
    (∀ x ∈ closedBall 0 (freeRadius w α A γ J B), ContDiffAt ℝ ∞ (P.classical w D G 1 V) x) ∧
    ∀ i, ∀ x ∈ closedBall 0 (freeRadius w α A γ J B), ContDiffAt ℝ ∞ (P.lowerTerms G V w i) x := by
  have h := b₀.mono (small.trans (curvatureLimit_le ..))
  exact ⟨fun x hu => P.leading_smooth V w s₀ p lγ h x cells hu,
    fun i x hu => P.lower_smooth V w s₀ p h x hu i⟩

include q₁ q₂ t grid hc size bB

theorem prices_exist :
    ∃ L₀ D₀, P.ControlledPrices w α A γ J B D G V L₀ D₀ := by
  have q := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  obtain ⟨hf,ha⟩ := P.polynomial_regularity V w s₀ p lγ cells b₀ small
  exact q.fixed_prices (free_pos bB w α A γ J) (cube_limit ..) hf ha

end KSVacuum.Haar.Forest.Rect.Mesh
