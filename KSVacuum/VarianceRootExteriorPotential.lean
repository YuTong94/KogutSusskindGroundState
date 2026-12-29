import KSVacuum.VarianceRootExteriorHessian
import KSVacuum.VarianceRootPairPull
import KSVacuum.VarianceRootPhysical
import KSVacuum.RectHomotopyDisplacement

/-!
# Physical comparison of the two leading potentials and their stationary points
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
open Jets
variable (W : Edge n m l → GroupQ) {S : ℕ}
  (eW : Curvature W δ)
  (a : Agree v S V W)

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
  influenceRate saddleChangeCost rowCost eleven variationBound

def stationaryExteriorRate (w : Window k) (α A γ J B : ℝ) :=
  min (influenceRate w α A γ J B) (min α γ/2/2)

include s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small eW a

theorem saddle_depth {μ : ℝ} (pm : 0 < μ) (um : μ ≤ influenceRate w α A γ J B) :
    |P.saddle w α A γ J B D G 1 V i - P.saddle w α A γ J B D G 1 W i| ≤
      saddleChangeCost w α A γ J B * depthWeight P.scalarGrid μ (P.representative v) S i := by
  by_cases h : P.scalarGrid.dist (P.representative v) i ≤ S
  · have u := P.saddle_weighted v V w s₀ p lγ t (σ := 1) (by simp)
      q₁ q₂ grid hc cells bB i size small W b₀ eW pm um a
    rw [mul_assoc,← exp_add] at u
    apply u.trans_eq
    rw [depthWeight,Nat.cast_sub h,Hessian.Grid.d]
    congr 2
    ring
  have j := P.saddle_core V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  have l := P.saddle_core W w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB eW size small
  apply (abs_sub _ _).trans
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  apply (add_le_add ((norm_le_pi_norm _ _).trans j) ((norm_le_pi_norm _ _).trans l)).trans
  rw [← two_mul,depthWeight,Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,
    mul_zero,exp_zero,mul_one,saddleChangeCost]
  exact le_max_left ..

theorem potential_pair :
    PotentialPair P.scalarGrid (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) 3 (freeRadius w α A γ J B) (variationBound w α A γ J)
      (min α γ) (eleven w α A γ J) (P.representative v) S
      (stationaryExteriorRate w α A γ J B) (saddleChangeCost w α A γ J B)
      (2*classicalBound w α A γ J 2) (P.classical w D G 1 V) (P.classical w D G 1 W) := by
  have q := lt_min p lγ
  have y := P.influence_positive V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small
  have h : 0 < stationaryExteriorRate w α A γ J B := lt_min y (half_pos (half_pos q))
  have l : stationaryExteriorRate w α A γ J B ≤ min α γ/2/2 := min_le_right ..
  have e := P.classical_decay s₀ p cells lγ (jetBound w 2) (σ := 1) (by simp)
  have c := small.trans (curvatureLimit_le ..)
  refine ⟨P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small,
    P.classical_well W w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB eW size small,
    free_pos bB w α A γ J,cube_limit ..,q,
    fun _ => P.leading_orders V w s₀ p lγ cells b₀ small,
    fun _ => P.leading_orders W w s₀ p lγ cells eW small,h,l,saddleChangeCost_nonneg ..,
    mul_nonneg zero_le_two e.nonneg,?_,?_⟩
  · exact fun i => P.saddle_depth v V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ i size small W eW a h
      (min_le_left ..)
  intro u hu
  exact e.depth_pair (b₀.mono c) (eW.mono c)
    ((mem_closedBall_zero_iff.mp hu).trans (below_core ..)) q (by linarith) a

end KSVacuum.Haar.Forest.Rect.Mesh
