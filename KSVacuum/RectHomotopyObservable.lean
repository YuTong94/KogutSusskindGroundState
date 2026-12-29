import KSVacuum.RectHomotopyDisplacement

/-!
# Local action evaluated on two nearby stationary branches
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
  (eV : Curvature V (curvatureLimit w α A γ J B/2))
  (eW : Curvature W (curvatureLimit w α A γ J B/2))
  {μ : ℝ} (pm : 0 < μ) (um : μ ≤ influenceRate w α A γ J B)
  (am : μ ≤ α) (gm : μ ≤ γ)
  (o : Agree (P.parentCell x) S V W)

def observableCost (w : Window k) (r : ℕ) (τ H₀ C : ℝ) :=
  2 * rootCost k 0 r τ (jetConstant w 0) H₀ +
    boundedOrders (actionPrice w r τ H₀) 1 * Hessian.price (multiplicity k*8) (16*τ) 3 * C

include hF hp o

theorem observable_change {y₀ y₁ : P.Scalar → ℝ}
    (a : Curvature V w.parent) (b : Curvature W w.parent)
    (hy : ‖y₀‖ ≤ w.core) (hz : ‖y₁‖ ≤ w.core) (e : μ ≤ 8*τ) (c : 0 ≤ C)
    (q : ∀ i, |y₀ i - y₁ i| ≤ C * exp (-μ*S) *
      exp (μ * P.scalarGrid.d (P.representative (P.parentCell x)) i)) :
    |P.rootAction w F V x y₀ - P.rootAction w F W x y₁| ≤
      observableCost w r τ H₀ C * exp (-μ*S) := by
  have t := tensor_nonneg hF
  have j := P.root_exterior x w (jetBound w 0) a hy hF hp t Fin.elim0 S b o
  rw [at_empty,at_empty] at j
  have n : 0 ≤ rootCost k 0 r τ (jetConstant w 0) H₀ := rootCost_nonneg t
  apply (abs_sub_le _ (P.rootAction w F W x y₀) _).trans
  rw [observableCost,add_mul,mul_assoc _ C]
  apply add_le_add
  · exact j.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg S))) (by positivity))
  exact Test.variation_bound (fun z hz => P.action_test x b (mem_closedBall_zero_iff.mp hz)
    hp hF 1) le_rfl (P.volume 0).2 (by positivity) (by positivity) (by linarith : μ ≤ 16*τ/2)
      (mul_nonneg c (exp_pos _).le) (mem_closedBall_zero_iff.mpr hy)
      (mem_closedBall_zero_iff.mpr hz) q

include s₀ p lγ cells bB size t q₁ q₂ grid hc eV eW pm um hσ in
theorem saddle_observable (e : μ ≤ 8*τ) :
    |evaluate F (root x) (P.saddleField w α A γ J B D G σ V) -
      evaluate F (root x) (P.saddleField w α A γ J B D G σ W)| ≤
      observableCost w r τ H₀ (saddleChangeCost w α A γ J B) * exp (-μ*S) := by
  have d := half_le_self (curvatureLimit_pos bB w α A γ J).le
  have u := d.trans (curvatureLimit_le ..)
  apply P.observable_change x V w hF hp W o (eV.mono u) (eW.mono u)
    (P.saddle_core V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB eV size d)
    (P.saddle_core W w s₀ p lγ t hσ q₁ q₂ grid hc cells bB eW size d) e
    (saddleChangeCost_nonneg ..)
  exact fun i => P.saddle_weighted _ V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB i size d W
    eV eW pm um o

end KSVacuum.Haar.Forest.Rect.Mesh
