import KSVacuum.RectLiftTangent

/-!
# A direct comparison with all nearby physical fields on their exact fibers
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
variable {X₀ : Edge n m l → Color}
variable (strict : δ < curvatureLimit w α A γ J B)
variable (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
open Linearized
open Jets
variable (f₀ : Edge N M T) (X₁ : Edge n m l → Color)
variable {W : ℝ → Edge n m l → GroupQ} {A₀ : Edge n m l → ℍ}
  (a : Tangent W A₀)

def competitor (U : Edge N M T → GroupQ) (i : P.Scalar) := P.residualLog U i.1 i.2

theorem competitor_norm (h : Curvature U δ) :
    ‖P.competitor U‖ ≤ angleCost k * δ := by
  rw [← P.bundle_norm]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg (angleCost_pos k).le h.nonneg)).mpr
    fun e => P.free_log h e

theorem competitor_gauge (h : Curvature U w.child) :
    changeFrame (P.fields w (P.block U) (P.bundle (P.competitor U)))
      (fun v => (P.forest.extend (P.separate U).1 v)⁻¹) = U := by
  rw [← P.from_fields]
  exact (P.all_regular w h).2

include s₀ p lγ t a₀ in
theorem competitor_energy (h : Curvature U w.child) (σ : ℝ) :
    P.classical w D G σ (P.block U) (P.competitor U) = classicalEnergy D G σ U := by
  have z := P.competitor_gauge U w h
  exact (classical_frame _ _ s₀ p t a₀ lγ σ).symm.trans (congrArg (classicalEnergy D G σ) z)

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ

theorem saddle_le (h : Curvature U w.child)
    (b : Curvature (P.block U) (curvatureLimit w α A γ J B))
    (l : ‖P.competitor U‖ ≤ freeRadius w α A γ J B) :
    classicalEnergy D G σ (P.saddleField w α A γ J B D G σ (P.block U)) ≤ classicalEnergy D G σ U := by
  have y := P.classical_well (P.block U) w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b size le_rfl
  exact (y.least (x := P.competitor U) (by rwa [mem_closedBall,dist_zero_right])).trans_eq
    (P.competitor_energy U w s₀ p cells lγ t h σ)

end KSVacuum.Haar.Forest.Rect.Mesh
