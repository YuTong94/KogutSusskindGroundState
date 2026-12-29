import KSVacuum.RectHomotopyQuadratic

/-!
# Values and directional derivatives of the classical roots at identity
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

theorem has_zero_slope {f : ℝ → ℝ} (h₀ : f 0 = 0)
    (a : Tendsto (fun h => h⁻¹^2 * f h) (𝓝[≠] 0) (𝓝 C)) : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,h₀,sub_zero,smul_eq_mul]
  have l : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have r := l.mul a
  rw [zero_mul] at r
  refine r.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have e : t ≠ 0 := ht
  field_simp

include s₀ p lγ cells bB size t q₁ q₂ grid hc

theorem child_flat : P.childValue w α A γ J B D G 1 x = 0 := by
  have a : Set.EqOn (P.pathRoot w α A γ J B D G 1 x) (fun _ => 0) (Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro r hr
    have u : |r| ≤ 1 := (abs_of_nonneg hr.1).trans_le hr.2
    change (∑ i ∈ Icc 3 10, evaluate (G 0 i) (root x)
      (P.saddleField w α A γ J B D G r 1)) = 0
    rw [P.saddle_one w s₀ p lγ t u q₁ q₂ grid hc cells bB size]
    apply Finset.sum_eq_zero
    intro i hi
    exact evaluate_flat _ (trivial N M T) (lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp hi).1)
  rw [childValue,P.saddle_one w s₀ p lγ t (by norm_num) q₁ q₂ grid hc cells bB size,
    intervalIntegral.integral_congr a]
  open Uneven.Slab.Elliptic.Exhaustion in
    simp [Responses.value,pairing,Energy.Flow.term,datum,chi_flat _ _ _ (trivial N M T)]

theorem parent_flat : P.parentValue w α A γ J B D G 1 v = 0 :=
  Finset.sum_eq_zero fun x _ => P.child_flat x w s₀ p lγ t q₁ q₂ grid hc cells bB size

theorem child_zero_rate :
    HasDerivAt (fun r => P.childValue w α A γ J B D G (exponential Z r) x) 0 0 := by
  apply has_zero_slope _ (P.child_quadratic x w s₀ p lγ t q₁ q₂ grid hc cells bB size Z)
  rw [(exponential_tangent Z).at_zero]
  exact P.child_flat x w s₀ p lγ t q₁ q₂ grid hc cells bB size

theorem parent_zero_rate :
    HasDerivAt (fun r => P.parentValue w α A γ J B D G (exponential Z r) v) 0 0 := by
  apply has_zero_slope _ (P.parent_quadratic v w s₀ p lγ t q₁ q₂ grid hc cells bB size Z)
  rw [(exponential_tangent Z).at_zero]
  exact P.parent_flat v w s₀ p lγ t q₁ q₂ grid hc cells bB size

end KSVacuum.Haar.Forest.Rect.Mesh
