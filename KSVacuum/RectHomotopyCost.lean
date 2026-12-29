import KSVacuum.RectHomotopyIntegral

/-!
# A common derivative bound per parent cell for the classical value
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
open MinimumPath
open Linearized
variable (Z : Edge n m l → Color) (h : ℝ)
variable {X₀ : Edge n m l → Color}
  (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
  (hs : σ ∈ Set.Ioo (0:ℝ) 1)
open Perturbed.Variance.Roots
variable {τ H₀ : ℝ} {F : Coefficient r} (hF : Controlled F τ H₀) (hp : 0 < τ)

attribute [local irreducible] graphPrice pathPrice jointPrice
variable (withinChart : ‖X₀‖ < chartRadius w α A γ J B)

def childPrice (w : Window k) (α A γ J B : ℝ) (i : ℕ) :=
  pathPrice w α A γ J B γ (3*Real.exp γ*J) 2 i + higherPrice w α A γ J B i

def parentPrice (w : Window k) (α A γ J B : ℝ) (i : ℕ) :=
  ((k:ℝ)+1)^3 * |childPrice w α A γ J B i|

theorem gather_count :
    ((univ.filter (fun x => P.parentCell x = v)).card:ℝ) ≤ ((k:ℝ)+1)^3 := by
  have e := P.cell_sum (fun j => if j = v then 1 else 0) (by intro; split <;> simp)
  simpa only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
    Finset.filter_eq',mem_univ,ite_true,card_singleton,Nat.cast_one] using e

include s₀ p lγ cells bB size t q₁ q₂ grid hc b₀ sδ withinChart

theorem child_cost :
    Costed (childPrice w α A γ J B) X₀
      (fun Z => P.childValue w α A γ J B D G (shiftedParent V Z) x) := by
  have e := P.trace_cost x V w s₀ p lγ t (σ := 0) (by norm_num) q₁ q₂ grid hc cells
    bB b₀ size sδ withinChart.le (tensor_bound cells lγ) lγ
  have m := P.path_integrated x V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size sδ withinChart
  have h := e.add m
  simp only [traceRoot,tensor_evaluates _ cells lγ] at h
  exact h

theorem parent_cost :
    Costed (parentPrice w α A γ J B) X₀
      (fun Z => P.parentValue w α A γ J B D G (shiftedParent V Z) v) := by
  have h := Costed.finsetBound
    (f := fun x Z => P.childValue w α A γ J B D G (shiftedParent V Z) x)
    (univ.filter (fun x => P.parentCell x = v))
    (fun x _ => P.child_cost x V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size sδ withinChart)
  exact h.mono (fun i => mul_le_mul (P.gather_count v) (le_abs_self _)
    ((P.child_cost (P.anchor v) V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size sδ withinChart).nonneg i)
    (by positivity))

end KSVacuum.Haar.Forest.Rect.Mesh
