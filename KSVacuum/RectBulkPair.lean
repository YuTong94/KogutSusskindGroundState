import KSVacuum.RectBulkEstimate
import KSVacuum.MorseLoss

/-!
# Identical polynomial for the box and the actual Haar fiber, with the sharper relative loss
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
variable (price : P.ControlledPrices w α A γ J B D G V L₀ D₀)
  (hz : 0 < z) (hz₁ : z ≤ 1) (sample : Sampling w α A γ J B ρ L₀ z)
  (en : P.Enclosed w V (freeRadius w α A γ J B) (threshold ρ z)
    (P.saddle w α A γ J B D G 1 V))
attribute [local irreducible] freeRadius curvatureLimit zLimit

def Both (w : Window k) (α A γ J B ρ z : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (D₀ : ℝ) :=
  let F := P.restrictedMass w (activity D G z) (chord (threshold ρ z)) V
  let Z := ∫ x in P.integrationBox w α A γ J B, P.scalarIntegrand D G z V w x
  F ≠ ⊤ ∧ P.BulkBound w α A γ J B ρ z D G V D₀ F.toReal ∧
    P.BulkBound w α A γ J B ρ z D G V D₀ Z ∧
    0 ≤ -log F.toReal + log Z ∧ -log F.toReal + log Z ≤
      4*Fintype.card P.Scalar*Scales.tail ((chargeWidth w α A γ J B ρ)^2/4) z

include s₀ p lγ cells bB b₀ small q₁ q₂ t grid hc size hρ price hz hz₁ sample en

theorem both_estimates : P.Both w α A γ J B ρ z D G V D₀ := by
  have h := b₀.mono (small.trans (curvatureLimit_le ..))
  have a := P.tube_measurable V w h (threshold ρ z)
  have w' : MeasurableSet (P.integrationBox w α A γ J B) := measurableSet_closedBall
  obtain ⟨i,s,o⟩ := P.nesting V w hρ hz en sample
  have f₁ := P.bulk_region V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small hρ
    price hz hz₁ sample a (s.trans o) i
  have f₂ := P.bulk_region V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small hρ
    price hz hz₁ sample w' o (i.trans s)
  have q := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  obtain ⟨hf,ha⟩ := P.polynomial_regularity V w s₀ p lγ cells b₀ small
  have eq := P.scalar_real V w h G D z _ f₁.1
  rw [cubeRadius,mul_div_cancel₀ _ (by norm_num)] at o
  have a₀ := q.comparison (free_pos bB w α A γ J) (cube_limit ..) hf ha price.1
    (tubeWidth_pos hρ w) hz hz₁ sample.2.1 sample.2.2 a w' o i s
  simp only [Both,eq,ENNReal.toReal_ofReal f₁.1.le]
  exact ⟨ENNReal.ofReal_ne_top,f₁,f₂,a₀⟩

end KSVacuum.Haar.Forest.Rect.Mesh
