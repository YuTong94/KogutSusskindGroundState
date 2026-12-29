import KSVacuum.RectHomotopyMotion
import KSVacuum.LocalJetIntegralBounds

/-!
# Uniform suppression of the higher rooted tensors at quadratic scale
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

def pathBill (α A C h : ℝ) (r : ℕ) :=
  |h|^(r-2) * (Series.cost α r * C^r * A)

theorem pathBill_limit (α A C : ℝ) (hr : r ∈ Icc 3 10) :
    Tendsto (fun h : ℝ => pathBill α A C h r) (𝓝[≠] 0) (𝓝 0) := by
  have q := (mem_Icc.mp hr).1
  have l : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [pathBill,abs_zero,zero_pow (show r-2 ≠ 0 by omega),zero_mul] using
    (l.abs.pow (r-2)).mul_const (Series.cost α r * C^r * A)

theorem pathBill_eq (α A C h : ℝ) (hr : r ∈ Icc 3 10) :
    Series.cost α r * (C*|h|)^r * A = |h|^2 * pathBill α A C h r := by
  have q := (mem_Icc.mp hr).1
  rw [pathBill,mul_pow,← mul_assoc (|h|^2),← pow_add,show 2+(r-2) = r by omega]
  ring

include s₀ p lγ cells bB size t q₁ q₂ grid hc

theorem path_price (small : ‖h • Z‖ ≤ chartRadius w α A γ J B) :
    |∫ s in (0:ℝ)..1, P.pathRoot w α A γ J B D G (exponential Z h) x s| ≤
      |h|^2 * ∑ r ∈ Icc 3 10, pathBill α A (pathCost w α A γ J B Z) h r := by
  apply integral_absolute
  intro s hs
  have a : |s| ≤ 1 := (abs_of_nonneg hs.1).trans_le hs.2
  have m := P.path_curvature w s₀ p lγ t a q₁ q₂ grid hc cells bB size Z h small
  unfold pathRoot higherAt
  rw [Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  obtain ⟨v,u⟩ := mem_Icc.mp hr
  have l := s₀ 0 r (by unfold Local.Listed; omega) (by simp; omega)
  rw [← pathBill_eq α A _ h hr]
  exact l.estimate (root x) p m

theorem path_remainder :
    Tendsto (fun h : ℝ => h⁻¹^2 *
      ∫ s in (0:ℝ)..1, P.pathRoot w α A γ J B D G (exponential Z h) x s)
      (𝓝[≠] 0) (𝓝 0) := by
  let C := pathCost w α A γ J B Z
  have u : Tendsto (fun h : ℝ => ∑ r ∈ Icc 3 10, pathBill α A C h r) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Icc 3 10) (fun r hr => pathBill_limit α A C hr)
  have z : Tendsto (fun h : ℝ => ‖h • Z‖) (𝓝[≠] 0) (𝓝 0) := by
    have l : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_smul,norm_zero] using (l.smul_const Z).norm
  refine squeeze_zero_norm' ?_ u
  filter_upwards [self_mem_nhdsWithin,
    z.eventually (gt_mem_nhds (chartRadius_pos bB w α A γ J))] with h ht e
  have a : h ≠ 0 := ht
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_inv,inv_pow,inv_mul_le_iff₀ (by positivity)]
  exact P.path_price x w s₀ p lγ t q₁ q₂ grid hc cells bB size Z h e.le

end KSVacuum.Haar.Forest.Rect.Mesh
