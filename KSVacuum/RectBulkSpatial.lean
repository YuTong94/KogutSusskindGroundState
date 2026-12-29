import KSVacuum.RectBulkCoefficients

/-!
# Converting tensor estimates on the rectangular fiber to the scalar derivative hypotheses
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
open Jets
variable {ε C C₀ D₀ : ℝ}

def boundedOrders (H : ℕ → ℝ) (n : ℕ) := ∑ r ∈ range (n+1), |H r|

theorem decays_spatial {F : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
    {Y : ℕ → ℝ} (v : ∀ r, [NeZero r] → P.Decays w r α (Y r) F)
    (p : 0 < α) (e : ε ≤ 4*α) (b : Curvature V w.parent) (a : ‖u‖ ≤ w.core)
    (d : ℕ) : Spatial P.scalarGrid ε d (boundedOrders Y d) u (F V) := by
  have l : ContDiffAt ℝ ∞ (F V) u := by
    apply contDiffAt_infty.mpr
    intro r
    exact ((v (r+1)).smooth b a).of_le (by exact_mod_cast Nat.le_succ r)
  refine ⟨l,sum_nonneg fun i _ => abs_nonneg _,?_⟩
  intro r hr j i y
  let _ : NeZero r := ⟨by have := i.isLt; omega⟩
  have h := v r
  have q : Y r ≤ boundedOrders Y d := (le_abs_self _).trans
    (single_le_sum (f := fun r => |Y r|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega)))
  apply (h.bound b a j).trans
  apply mul_le_mul q _ (exp_pos _).le (h.nonneg.trans q)
  rw [attenuate,Grid.d,exp_le_exp]
  have c := Nat.cast_le (α := ℝ) |>.mpr (Hessian.Coordinates.within P.scalarGrid j i y)
  linarith only [mul_le_mul_of_nonneg_left c (show 0 ≤ 4*α by positivity),
    mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) (P.scalarGrid.dist (j i) (j y)))]

def rawCost (w : Window k) (α A : ℝ) :=
  ∑ i ∈ range 4, boundedOrders (fun r => powerCost w α A r i) 8

include s₀ p b in
theorem lower_local (e : ε ≤ 4*α) (i : ℕ) (l : i ≤ 3)
    (hu : ‖u‖ ≤ w.core) : Spatial P.scalarGrid ε 8 (rawCost w α A) u (P.lowerTerms G V w i) := by
  have g : ∀ r, [NeZero r] → P.Decays w r α (powerCost w α A r i)
      (fun V => P.lowerTerms G V w i) := fun _ _ => P.power_decay w s₀ p l
  exact (P.decays_spatial V w u g p e b hu 8).weaken le_rfl le_rfl
    (single_le_sum (f := fun i => boundedOrders (fun r => powerCost w α A r i) 8)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_range.mpr (by omega)))

end KSVacuum.Haar.Forest.Rect.Mesh
