import KSVacuum.RectLiftExterior
import KSVacuum.VarianceRootLabel
import KSVacuum.LocalJetVariationBound

/-!
# Weighted displacement of every free coordinate under an exterior parent change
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
open Jets
variable {ε C C₀ D₀ : ℝ}

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
open Linearized
variable (Z : Edge n m l → Color) (h : ℝ)
variable {X₀ : Edge n m l → Color}
  (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
  (hs : σ ∈ Set.Ioo (0:ℝ) 1)
variable {τ H₀ : ℝ} {F : Coefficient r} (hF : Controlled F τ H₀) (hp : 0 < τ)
variable (W : Edge n m l → GroupQ) {S : ℕ}
  (eV : Curvature V δ)
  (eW : Curvature W δ)
  {μ : ℝ} (pm : 0 < μ) (um : μ ≤ influenceRate w α A γ J B)
  (am : μ ≤ α) (gm : μ ≤ γ)
  (o : Agree (P.parentCell x) S V W)

def saddleChangeCost (w : Window k) (α A γ J B : ℝ) :=
  max (2*w.core) (exteriorLoss w α A γ J B)

theorem saddleChangeCost_nonneg (w : Window k) (α A γ J B : ℝ) :
    0 ≤ saddleChangeCost w α A γ J B :=
  (exteriorLoss_nonneg ..).trans (le_max_right ..)

attribute [local irreducible] influenceRate saddleChangeCost

include s₀ p lγ cells bB size t q₁ q₂ grid hc small eV eW pm um hσ

theorem saddle_weighted (a : Agree v S V W) :
    |P.saddle w α A γ J B D G σ V i - P.saddle w α A γ J B D G σ W i| ≤
      saddleChangeCost w α A γ J B * exp (-μ*S) * exp (μ * P.scalarGrid.d (P.representative v) i) := by
  have sm := small
  have d := saddleChangeCost_nonneg w α A γ J B
  rw [P.representative_distance,mul_assoc,← exp_add]
  by_cases h : P.siteDist v i ≤ S
  · have n : Near (P.siteDist v i) v (P.location i) := (torus_iff _ _).mp le_rfl
    have t₀ := a.move n (R := S-P.siteDist v i) (by omega)
    have r := P.classical_exterior V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB eV i size sm W eW t₀
    rw [mul_right_comm (2 * classicalBound w α A γ J 1)] at r
    apply r.trans
    have le : exteriorLoss w α A γ J B ≤ saddleChangeCost w α A γ J B := by
      rw [saddleChangeCost]
      exact le_max_right ..
    refine mul_le_mul ((le_abs_self _).trans le) (exp_le_exp.mpr ?_) (exp_pos _).le d
    rw [Nat.cast_sub h]
    linarith only [mul_le_mul_of_nonneg_right um (sub_nonneg.mpr (Nat.cast_le.mpr h :
      (P.siteDist v i:ℝ) ≤ S))]
  have j := P.saddle_core V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB eV size sm
  have l := P.saddle_core W w s₀ p lγ t hσ q₁ q₂ grid hc cells bB eW size sm
  apply (abs_sub _ _).trans
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  apply (add_le_add ((norm_le_pi_norm _ _).trans j) ((norm_le_pi_norm _ _).trans l)).trans
  rw [← two_mul]
  have le : 2*w.core ≤ saddleChangeCost w α A γ J B := by
    rw [saddleChangeCost]
    exact le_max_left ..
  apply le.trans (le_mul_of_one_le_right d (one_le_exp_iff.mpr ?_))
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge h) :
    (S:ℝ) ≤ P.siteDist v i) pm.le]

end KSVacuum.Haar.Forest.Rect.Mesh
