import KSVacuum.RectHessianTrivial
import KSVacuum.HessianChartBasin

/-!
# Positive volume-independent radius and coupling thresholds for the stationary chart
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {w : Window k} {α C J R B β : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  {F H₀ : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c γ K σ z A : ℝ}
  {D : Responses g f c} {H : Entries} (s : Series.Admissible H α A) (p : 0 < α)
  (a : Assignment D γ J K) (lγ : 0 < γ) (q : Bounds w r C)
variable {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
  (hz : |z| ≤ 1) (e : z ≠ 0)

def allowance (c a : ℝ) := c / (1 + |a|)

theorem allowance_pos (hc : 0 < c) (a : ℝ) : 0 < allowance c a := by
  unfold allowance
  positivity

theorem allowance_bound (t : 0 ≤ R) (h : R ≤ allowance c C) : C * R ≤ c := by
  have e := (le_div_iff₀ (show 0 < 1 + |C| by positivity)).mp h
  linarith [mul_le_mul_of_nonneg_right (le_abs_self C) t]

def rowCost (w : Window k) (α A γ J : ℝ) :=
  matrixCost k (min α γ) (actionBound w 2 α A γ J)

def freeRadius (w : Window k) (α A γ J B : ℝ) :=
  min w.core (min (allowance (Linearized.gapConstant k B/8) (variationBound w α A γ J))
    (cubeSize (multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B)
      (rowCost w α A γ J) (variationBound w α A γ J) 3))

def forceLimit (w : Window k) (α A γ J B : ℝ) :=
  Hessian.force (multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B)
    (rowCost w α A γ J) (freeRadius w α A γ J B) 3

def zLimit (w : Window k) (α A γ J B : ℝ) :=
  min 1 (min (allowance (Linearized.gapConstant k B/8) (errorBound w α A))
    (allowance (forceLimit w α A γ J B/2) (forceBound w α A)))

attribute [local irreducible] rowCost actionBound variationBound errorBound forceBound

include bB in
theorem free_pos (w : Window k) (α A γ J : ℝ) : 0 < freeRadius w α A γ J B := by
  unfold freeRadius
  exact lt_min w.core_pos (lt_min (allowance_pos (div_pos (Linearized.gapConstant_pos k bB)
    (by norm_num : (0:ℝ)<8)) (variationBound w α A γ J)) (cubeSize_pos (multiplicity k*8) (2*min α γ)
      (Linearized.gapConstant k B) (rowCost w α A γ J) (variationBound w α A γ J) 3))

include bB in
theorem limit_pos (w : Window k) (α A γ J : ℝ) : 0 < forceLimit w α A γ J B := by
  unfold forceLimit
  exact Hessian.force_pos (multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B)
    (rowCost w α A γ J) 3 (free_pos bB w α A γ J)

include bB in
theorem z_pos (w : Window k) (α A γ J : ℝ) : 0 < zLimit w α A γ J B := by
  unfold zLimit
  exact lt_min one_pos (lt_min (allowance_pos (div_pos (Linearized.gapConstant_pos k bB)
    (by norm_num : (0:ℝ)<8)) (errorBound w α A)) (allowance_pos (half_pos (limit_pos bB w α A γ J)) (forceBound w α A)))

include bB in
theorem small_bills (t : |z| ≤ zLimit w α A γ J B) :
    |z| ≤ 1 ∧ |z| * errorBound w α A ≤ Linearized.gapConstant k B/8 ∧
    variationBound w α A γ J * freeRadius w α A γ J B ≤ Linearized.gapConstant k B/8 ∧
    |z| * forceBound w α A ≤ forceLimit w α A γ J B/2 := by
  unfold zLimit at t
  obtain ⟨h,t⟩ := le_min_iff.mp t
  obtain ⟨q,r⟩ := le_min_iff.mp t
  rw [mul_comm |z|,mul_comm |z|]
  have d : freeRadius w α A γ J B ≤ allowance (Linearized.gapConstant k B/8) (variationBound w α A γ J) := by
    unfold freeRadius
    exact le_trans (min_le_right w.core (min (allowance (Linearized.gapConstant k B/8) (variationBound w α A γ J))
      (cubeSize (multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B)
        (rowCost w α A γ J) (variationBound w α A γ J) 3))) (min_le_left _ _)
  exact ⟨h,allowance_bound (abs_nonneg z) q,
    allowance_bound (free_pos bB w α A γ J).le d,
    allowance_bound (abs_nonneg z) r⟩

end KSVacuum.Haar.Forest.Rect.Mesh
