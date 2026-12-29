import KSVacuum.RectMarginDrift

/-!
# The manuscript inclusions in the scalar variables of the Hessian and its Gaussian chart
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
variable (hz : z ≠ 0) (dz : |z| ≤ zLimit w α A γ J B)
open Real

def Enclosed (w : Window k) (V : Edge n m l → GroupQ) (R τ : ℝ) (y : P.Scalar → ℝ) :=
  closedBall y (ballSlope w / 2 * τ) ⊆ P.tube w V τ ∧
    P.tube w V τ ⊆ closedBall 0 (angleCost k * τ) ∧
      closedBall (0 : P.Scalar → ℝ) (angleCost k * τ) ⊆ closedBall 0 R

def roomBound (w : Window k) (R : ℝ) :=
  min (2*π) (min w.core (allowance R (angleCost k)))

theorem roomBound_pos (w : Window k) (a : 0 < R) : 0 < roomBound w R :=
  lt_min (by positivity) (lt_min w.core_pos (allowance_pos a _))

variable {τ : ℝ} (ep : 0 ≤ τ) (sm : τ ≤ roomBound w (freeRadius w α A γ J B))
  (hface : Curvature (P.saddleField w α A γ J B D G σ V) (τ/(2*π)))

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ b₀ sδ ep sm hface

theorem enclose_near
    (q : ‖u - P.saddle w α A γ J B D G σ V‖ ≤ ballSlope w / 2 * τ) :
    P.Enclosed w V (freeRadius w α A γ J B) τ u := by
  have v₀ := parent_half w sδ
  have d₀ := sδ.trans (half_le_self (curvatureLimit_pos bB w α A γ J).le)
  have s₁ := sm.trans (min_le_left ..)
  have s₂ := sm.trans (min_le_right ..)
  have y := P.saddle_half V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size d₀
  have r := P.tube_inner V w (b₀.mono v₀) ep s₁ (s₂.trans (min_le_left ..)) y hface
  refine ⟨?_,P.tube_outer V w (b₀.mono (v₀.trans (half_le_self w.parent_pos.le))) ep s₁,
    closedBall_subset_closedBall (allowance_bound ep (s₂.trans (min_le_right ..)))⟩
  intro x hx
  apply r
  rw [mem_closedBall,dist_eq_norm] at hx ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub x u _).trans
    ((add_le_add hx q).trans_eq (by ring))

theorem saddle_enclosed :
    P.Enclosed w V (freeRadius w α A γ J B) τ (P.saddle w α A γ J B D G σ V) := by
  refine P.enclose_near V w s₀ p lγ t _ hσ q₁ q₂ grid hc cells bB b₀ size sδ ep sm hface ?_
  rw [sub_self,norm_zero]
  have := ballSlope_pos w
  positivity

end KSVacuum.Haar.Forest.Rect.Mesh
