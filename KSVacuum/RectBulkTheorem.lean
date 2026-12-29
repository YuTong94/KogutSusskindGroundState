import KSVacuum.RectBulkDerivatives

/-!
# The volume-linear one-step expansion on both physical regions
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

def regularPrice (w : Window k) (α A B β : ℝ) :=
  onePrice w α A B β (stepExponent w α A (rateOf β) (matrixPrice B β) B)
    (stepInverse w α A (rateOf β) (matrixPrice B β) B)
    (stepJacobian w α A (rateOf β) (matrixPrice B β) B)

attribute [local irreducible] stepExponent stepInverse stepJacobian onePrice

include p hρ bB ratio₀ in
theorem one_step_bulk (A : ℝ) :
    Weak.small fun z => ∀ {n m l N M T X Y d : ℕ}
      [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
      [NeZero X] [NeZero Y] (P : Mesh k N M T n m l)
      {g f : AxisMap d} {c : ℝ}, P.StepData g f X Y c B β →
      FitsWindow n m l (marginDepth w α A (rateOf β) (matrixPrice B β) B z) →
      ∀ (G : Entries), Series.Admissible G α A → ClassicalSymmetry G →
      ∀ (D : Responses g f c) (V : Edge n m l → GroupQ),
      Round V (threshold ρ (k*z)) →
      P.Both w α A (rateOf β) (matrixPrice B β) B ρ z D G V
        (Fintype.card P.Scalar * regularPrice w α A B β) := by
  have d := step_exponent w α A (rateOf β) (matrixPrice B β) B
  have e := d.trans (show α ≤ 4*α by linarith)
  apply ((uniform_ready w hρ α A B β bB).and (chart_bulk w p bB hρ ratio₀ A e
    (stepInverse w α A (rateOf β) (matrixPrice B β) B)
    (stepJacobian w α A (rateOf β) (matrixPrice B β) B))).mono
  rintro z _ _ ⟨r,y⟩ n m l N M T X Y d _ _ _ _ _ _ _ _ P g f c st sz G a sym D V h
  have j := st.assignment P D
  have e' := st.exponent P
  have v := r (P.rate_positive w a p e' j bB)
  have s := sz.mono (le_max_left ..)
  have u := v.parent.trans (half_le_self (curvatureLimit_pos bB w α A _ _).le)
  have q := st.grids.child.east.toRepeats
  have l := st.grids.child.north.toRepeats
  have ct := P.chart_derivatives V w a p e' sym q l st.cover st.aspect j bB h.chordal s u
  exact y P st sz G a sym D V h ct

end KSVacuum.Haar.Forest.Rect.Mesh
