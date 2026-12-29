import KSVacuum.RectBulkPolynomial

/-!
# The two physical negative logarithms and the integrated correction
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

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth

def correctionIntegral (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (z : ℝ) :=
  ∫ t in (0:ℝ)..1, Perturbed.average z (cubic z (P.bulkInputs w α A γ J B D G V)) t

def PerSite (w : Window k) (α A γ J B ρ z : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (C : ℝ) :=
  let F := P.restrictedMass w (activity D G z) (chord (threshold ρ z)) V
  let Z := ∫ x in P.integrationBox w α A γ J B, P.scalarIntegrand D G z V w x
  let E := C * Fintype.card (Vert N M T) * z^4
  let P₀ := P.approximant w α A γ J B D G V z
  F ≠ ⊤ ∧ 0 < F.toReal ∧ 0 < Z ∧
    |-log F.toReal - P₀| ≤ E ∧ |-log Z - P₀| ≤ E ∧
    |P.correctionIntegral w α A γ J B D G V z - P.cubicValue w α A γ J B D G V z| ≤ E

include s₀ p lγ cells b₀ small t q₁ q₂ grid hc bB size hρ

theorem per_site (hz : 0 < z) (hu : z ≤ 1)
    (bulk : P.Both w α A γ J B ρ z D G V (Fintype.card P.Scalar * D₀))
    (price : P.ControlledPrices w α A γ J B D G V L₀ (Fintype.card P.Scalar * D₀)) :
    P.PerSite w α A γ J B ρ z D G V (siteCost D₀ (chargeWidth w α A γ J B ρ)) := by
  have r := (P.sample_positive V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small hρ).2
  obtain ⟨a,m,b,_⟩ := bulk
  refine ⟨a,m.1,b.1,m.per_site P V w hz r,b.per_site P V w hz r,?_⟩
  have q := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  obtain ⟨hf,ha⟩ := P.polynomial_regularity V w s₀ p lγ cells b₀ small
  have u := free_pos bB w α A γ J
  have h := q.regular_inputs u (cube_limit ..) hf ha
  have y := h.interpolation (q.compact_pin u) price.2 hz hu
  rw [← P.polynomial_value V w]
  apply y.trans
  apply le_trans _ (volume_loss r hz P.volume_count (D := D₀))
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (exp_pos _).le)

end KSVacuum.Haar.Forest.Rect.Mesh
