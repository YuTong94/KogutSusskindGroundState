import KSVacuum.RectMarginStep

/-!
# Uniform coefficient and influence bounds in the small spacing regime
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
variable {δ : ℝ} (b₀ : Curvature V δ) (i : P.Scalar)
variable (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
variable {X₀ : Edge n m l → Color}
variable (strict : δ < curvatureLimit w α A γ J B)
variable (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
open Linearized
open Jets
variable (f₀ : Edge N M T) (X₁ : Edge n m l → Color)
open Real
variable {ρ : ℝ} (hρ : 0 < ρ) (ra : RatioOK k E) (lin : P.LinearEstimate D E)
  (ready : Ready w α A γ J B ρ z) (room : FitsWindow n m l (marginDepth w α A γ J B z))
  (curv : Round V (threshold ρ (k*z)))
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms
variable [NeZero X] [NeZero Y]
variable (st : P.StepData g f X Y c B β)
  (ratio₀ : RatioOK k (ratePrice B β))

abbrev rateOf (β : ℝ) := β/2/2/2
abbrev matrixPrice (B β : ℝ) := Exhaustion.Energy.Flow.matrixCost B β

include s₀ p lγ cells bB P in
theorem rate_positive : 0 < influenceRate w α A γ J B := by
  have v := P.effective_decay s₀ p cells lγ (jetBound w 2) (z := 1) (by simp) one_ne_zero
  have t := lt_min p lγ
  exact half_pos (decay_range (mul_pos two_pos t) (gapConstant_pos k bB)
    (matrixCost_nonneg k t v.nonneg)).1

include st

omit [NeZero l] [NeZero T] in
theorem StepData.responses : Nonempty (Responses g f c) :=
  Exhaustion.Energy.Flow.responses st.cover st.aspect

omit [NeZero l] [NeZero T] in
theorem StepData.assignment (D : Responses g f c) :
    Assignment D (rateOf β) (matrixPrice B β) (8192*B) :=
  D.assignment st.cover st.aspect st.scale_bound st.rate st.test

omit [NeZero l] [NeZero T] in
theorem StepData.exponent : 0 < rateOf β := half_pos (half_pos (half_pos st.rate.pos))

include hρ s₀ p in
theorem StepData.spacing :
    Weak.small fun z => Ready w α A (rateOf β) (matrixPrice B β) B ρ z := by
  obtain ⟨D⟩ := st.responses P
  exact spacing_ready w st.rate.positive hρ
    (P.rate_positive w s₀ p (st.exponent P) (st.assignment P D) st.rate.positive)

end KSVacuum.Haar.Forest.Rect.Mesh
