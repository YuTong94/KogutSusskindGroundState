import KSVacuum.VarianceRootCongruence
import KSVacuum.VarianceRootFirst
import KSVacuum.VarianceRootCells

/-!
# Exactly which original input rows enter a physical rooted coefficient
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

/-- All listed rows through the indicated order agree except the separately supplied
quadratic form. Changes in unlisted tensor entries are immaterial. -/
def RowsThrough (o : ℕ) (G F : Entries) :=
  ∀ j ≤ o, ∀ d, Local.Listed j d → (j,d) ≠ (0,2) → G j d = F j d

variable (a : RowsThrough o G F)
include a

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
  rowCost clipRadius extended inverseField Perturbed.Radial.truncate

theorem rows_classical (σ : ℝ) (D : Responses g f c) :
    P.classical w D G σ V = P.classical w D F σ V := by
  have e : (higher G : (Edge N M T → GroupQ) → ℝ) = higher F := by
    funext U
    apply sum_congr rfl
    intro i hi
    rw [mem_Icc] at hi
    rw [a 0 (Nat.zero_le _) i (by unfold Local.Listed; omega) (by simp; omega)]
  simp only [classical,Function.comp_def,fiberEnergy,classicalEnergy,e]

attribute [local irreducible] classical

theorem rows_interaction {j : ℕ} (hj : j < o) :
    P.interactionRoot w G V (j+1) x = P.interactionRoot w F V (j+1) x := by
  funext y
  apply sum_congr rfl
  intro i hi
  rw [mem_Icc] at hi
  rw [a (j+1) hj i (by unfold Local.Listed; omega) (by simp)]

theorem rows_lower {j : ℕ} (hj : j < o) :
    P.lowerTerms G V w j = P.lowerTerms F V w j := by
  have q : P.interaction G V w (j+1) = P.interaction F V w (j+1) := by
    funext y
    rw [← P.interaction_total,← P.interaction_total]
    exact sum_congr rfl fun x _ => congrFun (P.rows_interaction x V w a hj) y
  by_cases l : j = 0
  · subst j
    simp only [lowerTerms,ite_true,Nat.zero_add] at q ⊢
    rw [q]
  simp only [lowerTerms,ite_eq_right l,q]

theorem rows_raw (b : P.RawRoot) {j : ℕ} (hj : j < o) :
    P.rawTerm w G V b j = P.rawTerm w F V b j := by
  cases b with
  | inl x => simp only [rawTerm,Sum.elim_inl,P.rows_interaction x V w a hj]
  | inr _ => rfl

theorem rows_inputs (α A γ J B : ℝ) (D : Responses g f c) {j : ℕ} (hj : j < o) :
    P.bulkInputs w α A γ J B D G V j = P.bulkInputs w α A γ J B D F V j := by
  unfold bulkInputs inputs
  rw [P.rows_classical V w a 1 D,P.rows_lower V w a hj]

theorem rows_root_inputs (α A γ J B : ℝ) (D : Responses g f c) (b : P.BulkRoot)
    {j : ℕ} (hj : j < o) :
    P.bulkRootInputs w α A γ J B D G V b j = P.bulkRootInputs w α A γ J B D F V b j := by
  unfold bulkRootInputs Perturbed.Variance.Roots.pull
  rw [P.rows_classical V w a 1 D]
  cases b with
  | inl t => simp only [Perturbed.Variance.Roots.branch,Sum.elim_inl,P.rows_raw V w a t hj]
  | inr _ => rfl

attribute [local irreducible] bulkInputs bulkRootInputs

theorem root_field_congr (α A γ J B : ℝ) (D : Responses g f c) (b : P.BulkRoot)
    {j : ℕ} (hj : j < o) :
    P.rootField w α A γ J B D G V j b = P.rootField w α A γ J B D F V j b :=
  part_congr (fun _ hi => P.rows_inputs V w a α A γ J B D (hi.trans_lt hj))
    (fun _ hi => P.rows_root_inputs V w a α A γ J B D b (hi.trans_lt hj))

theorem root_difference (α A γ J B : ℝ) (D : Responses g f c) (b : P.BulkRoot)
    (y : P.Scalar → ℝ) :
    P.rootField w α A γ J B D G V o b y - P.rootField w α A γ J B D F V o b y =
      P.bulkRootInputs w α A γ J B D G V b o y - P.bulkRootInputs w α A γ J B D F V b o y :=
  part_difference (fun _ => P.rows_inputs V w a α A γ J B D)
    (fun _ => P.rows_root_inputs V w a α A γ J B D b) y

end KSVacuum.Haar.Forest.Rect.Mesh
