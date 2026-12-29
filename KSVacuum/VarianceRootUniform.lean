import KSVacuum.VarianceRootParent
import KSVacuum.RectBulkUniformSite

/-!
# Uniform rooted logarithms in the two physical domains and for the Gaussian interpolation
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
open Perturbed.Variance.Roots
variable {ρ τ D₀ L₀ : ℝ} (hρ : 0 < ρ) (ready : Ready w α A γ J B ρ z)
  (room : FitsWindow n m l (marginDepth w α A γ J B z))
  (curv : Round V (threshold ρ (k*z)))
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms
variable [NeZero X] [NeZero Y]
variable (st : P.StepData g f X Y c B β)
  (ratio₀ : RatioOK k (ratePrice B β))

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth

def RootedPerSite (w : Window k) (α A γ J B ρ z : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (C : ℝ) : Prop :=
  let F := P.restrictedMass w (activity D G z) (chord (threshold ρ z)) V
  let Z := ∫ x in P.integrationBox w α A γ J B, P.scalarIntegrand D G z V w x
  let E := C * Fintype.card (Vert N M T) * z^4
  let H := ∑ v, P.parentExpansion w α A γ J B D G V z v
  P.ParentExpansion w α A γ J B D G V ∧
  F ≠ ⊤ ∧ 0 < F.toReal ∧ 0 < Z ∧
    |-log F.toReal - H| ≤ E ∧ |-log Z - H| ≤ E ∧
    |P.correctionIntegral w α A γ J B D G V z - ∑ v, P.parentCubic w α A γ J B D G V z v| ≤ E

theorem ParentExpansion.per_site {C : ℝ} (a : P.ParentExpansion w α A γ J B D G V)
    (u : P.PerSite w α A γ J B ρ z D G V C) :
    P.RootedPerSite w α A γ J B ρ z D G V C := by
  refine ⟨a,?_⟩
  dsimp only [PerSite] at u
  rw [a.total z,a.1.parent_cubic z] at u
  exact u

attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian

include p hρ bB ratio₀ in
theorem uniform_rooted_expansion (A : ℝ) :
    Weak.small fun z => ∀ {n m l N M T X Y d : ℕ}
      [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
      [NeZero X] [NeZero Y] (P : Mesh k N M T n m l)
      {g f : AxisMap d} {c : ℝ}, P.StepData g f X Y c B β →
      FitsWindow n m l (marginDepth w α A (rateOf β) (matrixPrice B β) B z) →
      ∀ (G : Entries), Series.Admissible G α A → ClassicalSymmetry G →
      ∀ (D : Responses g f c) (V : Edge n m l → GroupQ),
      Round V (threshold ρ (k*z)) →
      P.RootedPerSite w α A (rateOf β) (matrixPrice B β) B ρ z D G V (stepConstant w α A B β ρ) := by
  apply ((uniform_ready w hρ α A B β bB).and (uniform_expansion w p bB hρ ratio₀ A)).mono
  rintro z _ _ ⟨r,y⟩ n m l N M T X Y d _ _ _ _ _ _ _ _ P g f c st sz G a sym D V h
  have j := st.assignment P D
  have e := st.exponent P
  have v := r (P.rate_positive w a p e j bB)
  have s := sz.mono (le_max_left ..)
  have u := v.parent.trans (half_le_self (curvatureLimit_pos bB w α A _ _).le)
  have q := st.grids.child.east.toRepeats
  have l := st.grids.child.north.toRepeats
  have o := P.parent_expansion V w a p e sym q l st.cover st.aspect j bB h.chordal s u
  exact ParentExpansion.per_site P V w o (y P st sz G a sym D V h)

end KSVacuum.Haar.Forest.Rect.Mesh
