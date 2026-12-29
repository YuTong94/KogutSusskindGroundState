import KSVacuum.RectBulkOrders

/-!
# Identifying the restricted Haar fiber integral with the nonnegative scalar integral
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

def activity (D : Responses g f c) (G : Entries) (z : ℝ) (U : Edge N M T → GroupQ) :=
  ENNReal.ofReal (exp (-Series.action D G z U))

def scalarIntegrand (D : Responses g f c) (G : Entries) (z : ℝ)
    (V : Edge n m l → GroupQ) (w : Window k) (u : P.Scalar → ℝ) :=
  exp (-P.classical w D G 1 V u / z - cubic z (P.lowerTerms G V w) u)

include b in
theorem scalar_mass (G : Entries) (D : Responses g f c) (z τ : ℝ) :
    P.restrictedMass w (activity D G z) (chord τ) V =
      ∫⁻ u in P.tube w V τ, ENNReal.ofReal (P.scalarIntegrand D G z V w u) := by
  rw [restrictedMass,← P.bundle_volume.setLIntegral_comp_preimage_emb
    P.unbundle.symm.measurableEmbedding]
  apply setLIntegral_congr_fun (P.tube_measurable V w b τ)
  intro x hx
  have a := P.sheet_positive w (z := (V,P.bundle x)) ⟨b,hx.1⟩
  dsimp only
  rw [scalarIntegrand,P.integrand V w x G D z a,ENNReal.ofReal_mul a.le]
  rfl

include b in
theorem scalar_real (G : Entries) (D : Responses g f c) (z τ : ℝ)
    (h : 0 < ∫ u in P.tube w V τ, P.scalarIntegrand D G z V w u) :
    P.restrictedMass w (activity D G z) (chord τ) V =
      ENNReal.ofReal (∫ u in P.tube w V τ, P.scalarIntegrand D G z V w u) := by
  rw [P.scalar_mass V w b]
  have g : IntegrableOn (P.scalarIntegrand D G z V w) (P.tube w V τ) := by
    by_contra a
    exact h.ne' (integral_undef a)
  exact (ofReal_integral_eq_lintegral_ofReal g
    (Eventually.of_forall fun x => (exp_pos _).le)).symm

end KSVacuum.Haar.Forest.Rect.Mesh
