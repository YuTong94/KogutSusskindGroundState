import KSVacuum.RectGaugeFrames
import KSVacuum.RectHessianInterpolation

/-!
# Explicit error tolerance for a flat comparison in each window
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
  (r : P.FrameCheck w D G σ R ε V T₀)

def trialWidth (w : Window k) (α A γ J B : ℝ) :=
  width k (min α γ) (2*Linearized.gapConstant k B) (actionBound w 2 α A γ J)

def tolerance (w : Window k) (α A γ J B : ℝ) :=
  min (allowance (Linearized.gapConstant k B/4)
      (windowCount (multiplicity k*8) (trialWidth w α A γ J B) 3 * 9))
    (allowance (forceLimit w α A γ J B / 2) 3)

attribute [local irreducible] trialWidth forceLimit totalCost

include bB in
theorem tolerance_pos (w : Window k) (α A γ J : ℝ) : 0 < tolerance w α A γ J B := by
  unfold tolerance
  exact lt_min (allowance_pos (div_pos (Linearized.gapConstant_pos k bB) (by norm_num)) _)
    (allowance_pos (half_pos (limit_pos bB w α A γ J)) _)

include bB in
theorem tolerance_bound (w : Window k) (α A γ J : ℝ) :
    loss k (trialWidth w α A γ J B) (tolerance w α A γ J B) ≤ Linearized.gapConstant k B/4 ∧
      3*tolerance w α A γ J B ≤ forceLimit w α A γ J B/2 := by
  have h := (tolerance_pos bB w α A γ J).le
  rw [loss,← mul_assoc]
  exact ⟨allowance_bound h (min_le_left _ _),allowance_bound h (min_le_right _ _)⟩

def GoodFrame (w : Window k) (D : Responses g f c) (G : Entries) (σ α A γ J B : ℝ)
    (V : Edge n m l → GroupQ) (T₀ : P.Scalar → Vert n m l → GroupQ) :=
  P.FrameCheck w D G σ (trialWidth w α A γ J B) (tolerance w α A γ J B) V T₀ ∧
    P.ForceCheck w D G σ (tolerance w α A γ J B) V T₀

end KSVacuum.Haar.Forest.Rect.Mesh
