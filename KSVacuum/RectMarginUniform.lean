import KSVacuum.RectMarginRates

/-!
# Choice of the spacing before any volume, word or holonomy is specified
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

def Interior (P : Mesh k N M T n m l) (w : Window k)
    (α A B β ρ z : ℝ) {d : ℕ} {g f : AxisMap d} {c : ℝ}
    (D : Responses g f c) (G : Entries) (σ : ℝ) (V : Edge n m l → GroupQ) :=
  let γ := rateOf β
  let J := matrixPrice B β
  Round (P.saddleField w α A γ J B D G σ V) (threshold ρ z/2) ∧
    P.Enclosed w V (freeRadius w α A γ J B) (threshold ρ z)
      (P.saddle w α A γ J B D G σ V) ∧
    P.Enclosed w V (freeRadius w α A γ J B) (threshold ρ z)
      (P.stationaryAt w α A γ J B (P.effective w D G z V))

include hρ in
theorem uniform_ready (α A B β : ℝ) (bB : 0 < B) :
    Weak.small fun z => 0 < influenceRate w α A (rateOf β) (matrixPrice B β) B →
      Ready w α A (rateOf β) (matrixPrice B β) B ρ z := by
  by_cases p : 0 < influenceRate w α A (rateOf β) (matrixPrice B β) B
  · exact (spacing_ready w bB hρ p).mono fun _ _ _ h _ => h
  exact ⟨1/2,by norm_num,by norm_num,fun _ _ _ h => (p h).elim⟩

include p hρ bB ratio₀ in
theorem uniform_margin (A : ℝ) :
    Weak.small fun z => ∀ {n m l N M T X Y d : ℕ}
      [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
      [NeZero X] [NeZero Y] (P : Mesh k N M T n m l)
      {g f : AxisMap d} {c : ℝ}, P.StepData g f X Y c B β →
      FitsWindow n m l (marginDepth w α A (rateOf β) (matrixPrice B β) B z) →
      ∀ (G : Entries), Series.Admissible G α A → ClassicalSymmetry G →
      ∀ (D : Responses g f c) (V : Edge n m l → GroupQ),
      Round V (threshold ρ (k*z)) → ∀ σ, |σ| ≤ 1 → P.Interior w α A B β ρ z D G σ V := by
  apply (uniform_ready w hρ α A B β bB).mono
  intro z _ _ price n m l N M T X Y d _ _ _ _ _ _ _ _ P g f c st sz G s₀ sym D V h σ hσ
  have a := st.assignment P D
  have b := st.exponent P
  have e := P.rate_positive w s₀ p b a bB
  exact st.grids.interior P V w s₀ p b sym hσ st.cover st.aspect a hρ
    (price e) sz h st.scale_bound st.rate ratio₀

end KSVacuum.Haar.Forest.Rect.Mesh
