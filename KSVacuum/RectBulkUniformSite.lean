import KSVacuum.RectBulkPhysical

/-!
# A common fourth-order per-site bound over all allowed rectangular counts and parent fields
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
variable {ρ τ D₀ L₀ : ℝ} (hρ : 0 < ρ) (ready : Ready w α A γ J B ρ z)
  (room : FitsWindow n m l (marginDepth w α A γ J B z))
  (curv : Round V (threshold ρ (k*z)))
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms
variable [NeZero X] [NeZero Y]
variable (st : P.StepData g f X Y c B β)
  (ratio₀ : RatioOK k (ratePrice B β))

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
variable {C₀ : ℝ}

def stepConstant (w : Window k) (α A B β ρ : ℝ) :=
  siteCost (regularPrice w α A B β) (chargeWidth w α A (rateOf β) (matrixPrice B β) B ρ)

section
attribute [local irreducible] regularPrice siteCost

theorem stepConstant_pos (w : Window k) (α A B β ρ : ℝ) :
    0 < stepConstant w α A B β ρ := by
  rw [stepConstant]
  exact siteCost_pos (regularPrice w α A B β) (chargeWidth w α A (rateOf β) (matrixPrice B β) B ρ)

end

attribute [local irreducible] stepExponent stepInverse stepJacobian inputRate inputCost extensivePrice

include p hρ bB ratio₀ in
theorem uniform_expansion (A : ℝ) :
    Weak.small fun z => ∀ {n m l N M T X Y d : ℕ}
      [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
      [NeZero X] [NeZero Y] (P : Mesh k N M T n m l)
      {g f : AxisMap d} {c : ℝ}, P.StepData g f X Y c B β →
      FitsWindow n m l (marginDepth w α A (rateOf β) (matrixPrice B β) B z) →
      ∀ (G : Entries), Series.Admissible G α A → ClassicalSymmetry G →
      ∀ (D : Responses g f c) (V : Edge n m l → GroupQ),
      Round V (threshold ρ (k*z)) →
      P.PerSite w α A (rateOf β) (matrixPrice B β) B ρ z D G V (stepConstant w α A B β ρ) := by
  apply ((uniform_ready w hρ α A B β bB).and (one_step_bulk w p bB hρ ratio₀ A)).mono
  rintro z hz hu ⟨r,y⟩ n m l N M T X Y d _ _ _ _ _ _ _ _ P g f c st sz G a sym D V h
  have j := st.assignment P D
  have e := st.exponent P
  have v := r (P.rate_positive w a p e j bB)
  have s := sz.mono (le_max_left ..)
  have u := v.parent.trans (half_le_self (curvatureLimit_pos bB w α A _ _).le)
  have q := st.grids.child.east.toRepeats
  have l := st.grids.child.north.toRepeats
  have ct := P.chart_derivatives V w a p e sym q l st.cover st.aspect j bB h.chordal s u
  have m := (step_exponent w α A (rateOf β) (matrixPrice B β) B).trans
    (show α ≤ 4*α by linarith)
  have z₁ := P.chart_local V w a p e sym q l st.cover st.aspect j bB h.chordal s u m ct
  have z₂ := P.derivative_prices V w (input_rate_pos ct.rate) z₁
  exact P.per_site V w a p e sym q l st.cover st.aspect j bB h.chordal s u hρ hz hu.le
    (y P st sz G a sym D V h) z₂

end KSVacuum.Haar.Forest.Rect.Mesh
