import KSVacuum.RectMarginThreshold

/-!
# Uniform half-threshold interior for the homotopy and the two regular-fiber inclusions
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

include s₀ p lγ cells bB t q₁ q₂ grid hc hσ hρ ra lin ready room curv

theorem stationary_interior :
    Curvature (P.saddleField w α A γ J B D G σ V) (threshold ρ z/(2*π)) := by
  have h := threshold_pos hρ ready.positive
  refine ⟨by positivity,fun x i j => ?_⟩
  apply (P.stationary_margin x V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB curv.chordal (room.mono (le_max_left _ _)) ready.parent
    i j (room.mono (le_max_right _ _)) ready.chart lin).trans
  refine (add_le_add (add_le_add (ra.spend ready.positive hρ) ready.quadratic) ready.exterior).trans_eq ?_
  ring

theorem stationary_round :
    Round (P.saddleField w α A γ J B D G σ V) (threshold ρ z/2) := by
  have h := threshold_pos hρ ready.positive
  have s : threshold ρ z ≤ 2*π := ready.child.trans ((min_le_right ..).trans (min_le_left ..))
  have sm := (half_le_self h.le).trans s
  rw [round_iff _ (half_pos h).le sm]
  refine (P.stationary_interior V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB hρ ra lin ready room curv).mono ?_
  rw [show threshold ρ z / (2*π) = threshold ρ z / 2 / π by ring]
  exact (chord_bounds (half_pos h).le sm).1

theorem classical_ball : P.Enclosed w V (freeRadius w α A γ J B) (threshold ρ z) (P.saddle w α A γ J B D G σ V) :=
  P.saddle_enclosed V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB curv.chordal (room.mono (le_max_left _ _)) ready.parent
    (threshold_pos hρ ready.positive).le (ready.child.trans (min_le_right ..))
    (P.stationary_interior V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB hρ ra lin ready room curv)

omit hσ in
theorem effective_ball : P.Enclosed w V (freeRadius w α A γ J B) (threshold ρ z) (P.stationaryAt w α A γ J B (P.effective w D G z V)) :=
  P.corrected_enclosed V w s₀ p lγ t q₁ q₂ grid hc cells bB curv.chordal (room.mono (le_max_left _ _)) ready.parent
    ready.positive.ne' ready.limit (threshold_pos hρ ready.positive).le (ready.child.trans (min_le_right ..))
    (P.stationary_interior V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB hρ ra lin ready room curv) ready.drift

end KSVacuum.Haar.Forest.Rect.Mesh
