import KSVacuum.RectBulkDomains

/-!
# Physical logarithmic estimate for every region between the two integration bounds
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

def BulkBound (w : Window k) (α A γ J B ρ z : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (D₀ : ℝ) (Z : ℝ) :=
  let n₀ := Fintype.card P.Scalar
  let τ := chargeWidth w α A γ J B ρ
  let u := P.saddle w α A γ J B D G 1 V
  let E₀ := P.classical w D G 1 V u
  let Y := P.bulkInputs w α A γ J B D G V
  0 < Z ∧ |-log Z - (E₀/z - log ((√(2*π*z))^n₀) + polynomial Y z)| ≤
    82*D₀*z^4 + 4*n₀*Scales.tail (τ^2/4) z

attribute [local irreducible] freeRadius curvatureLimit zLimit

include s₀ p lγ cells bB b₀ small q₁ q₂ t grid hc size hρ

include P in
theorem sample_positive :
    0 < cubeRadius w α A γ J B ∧ 0 < chargeWidth w α A γ J B ρ := by
  have q := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  exact ⟨half_pos (q.sample_pos (free_pos bB w α A γ J)),(q.widths (tubeWidth_pos hρ w)).1⟩

theorem bulk_region {S : Set (P.Scalar → ℝ)}
    (price : P.ControlledPrices w α A γ J B D G V L₀ D₀)
    (hz : 0 < z) (hu : z ≤ 1) (r : Sampling w α A γ J B ρ L₀ z)
    (meas : MeasurableSet S)
    (o : S ⊆ closedBall (P.saddle w α A γ J B D G 1 V) (2*cubeRadius w α A γ J B))
    (i : closedBall (P.saddle w α A γ J B D G 1 V) (Perturbed.width (tubeWidth w ρ) z) ⊆ S) :
    P.BulkBound w α A γ J B ρ z D G V D₀ (∫ x in S, P.scalarIntegrand D G z V w x) := by
  have q := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  obtain ⟨hf,ha⟩ := P.polynomial_regularity V w s₀ p lγ cells b₀ small
  rw [cubeRadius,mul_div_cancel₀ _ (by norm_num)] at o
  exact q.physical (free_pos bB w α A γ J) (cube_limit ..) hf ha price.1 price.2
    (tubeWidth_pos hρ w) hz hu r.2.1 r.2.2 meas o i

end KSVacuum.Haar.Forest.Rect.Mesh
