import KSVacuum.RectBranchChart

/-!
# A common positive chart radius for all orders of the two stationary maps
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

include s₀ p lγ cells bB b₀ size sδ hX t q₁ q₂ grid hc

include hσ in
theorem classical_control :
    BranchControl (freeRadius w α A γ J B) (fun X => P.classical w D G σ (shiftedParent V X)) X₀
      (minimizerCost w α A γ J B) := by
  have y : ∀ᶠ Z in 𝓝 X₀, Well P.scalarGrid (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) (variationBound w α A γ J) 3
      (P.classical w D G σ (shiftedParent V Z)) :=
    (chart_admission V w bB b₀ sδ hX).mono fun Z h =>
      P.classical_well (shiftedParent V Z) w s₀ p lγ t hσ q₁ q₂ grid hc cells bB h size le_rfl
  have v₀ := y.self_of_nhds.basin.mem
  rw [mem_closedBall,dist_zero_right] at v₀
  exact control_branch (K := fun j => classicalBound w α A γ J (j+1))
    (free_pos bB w α A γ J) y (fun j =>
      P.force_classical w (jetBound w (j+1)) (b₀.mono (parent_half w sδ))
        (v₀.trans (below_core ..)) (hX.trans (chartRadius_lt ..).le) s₀ p cells lγ hσ)

theorem corrected_control (e : z ≠ 0) (dz : |z| ≤ zLimit w α A γ J B) :
    BranchControl (freeRadius w α A γ J B) (fun X => P.effective w D G z (shiftedParent V X)) X₀
      (correctedCost w α A γ J B) := by
  have y : ∀ᶠ Z in 𝓝 X₀, Well P.scalarGrid (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) (variationBound w α A γ J) 3
      (P.effective w D G z (shiftedParent V Z)) :=
    (chart_admission V w bB b₀ sδ hX).mono fun Z h =>
      P.effective_well (shiftedParent V Z) w s₀ p lγ t q₁ q₂ grid hc cells bB h size le_rfl e dz
  have v₀ := y.self_of_nhds.basin.mem
  rw [mem_closedBall,dist_zero_right] at v₀
  exact control_branch (K := fun j => actionBound w (j+1) α A γ J)
    (free_pos bB w α A γ J) y (fun j =>
      P.force_effective w (jetBound w (j+1)) (b₀.mono (parent_half w sδ))
        (v₀.trans (below_core ..)) (hX.trans_lt (chartRadius_lt ..)) s₀ p cells lγ
        (small_bills bB dz).1 e)

end KSVacuum.Haar.Forest.Rect.Mesh
