import KSVacuum.RectHessianRadii

/-!
# A uniform stationary chart for the corrected energy at a trivial parent
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {w : Window k} {α C J R B β : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  {F H₀ : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c γ K σ z A : ℝ}
  {D : Responses g f c} {H : Entries} (s : Series.Admissible H α A) (p : 0 < α)
  (a : Assignment D γ J K) (lγ : 0 < γ) (q : Bounds w r C)
variable {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
  (hz : |z| ≤ 1) (e : z ≠ 0)

attribute [local irreducible] errorBound forceBound totalCost

theorem cube_limit (w : Window k) (α A γ J B : ℝ) :
    freeRadius w α A γ J B ≤ cubeSize (multiplicity k*8) (2*min α γ)
      (Linearized.gapConstant k B) (rowCost w α A γ J) (variationBound w α A γ J) 3 := by
  unfold freeRadius
  exact (min_le_right _ _).trans (min_le_right _ _)

theorem below_core (w : Window k) (α A γ J B : ℝ) : freeRadius w α A γ J B ≤ w.core :=
  min_le_left _ _

include s p lγ cells bB e

theorem stationary_of_frames (t : |z| ≤ zLimit w α A γ J B)
    (b : Curvature V w.parent) {E : ℝ} (small : E ≤ 3*Linearized.gapConstant k B/8)
    (frame : Frames P.scalarGrid
      (width k (min α γ) (2*Linearized.gapConstant k B) (actionBound w 2 α A γ J))
      (2*Linearized.gapConstant k B) E (matrix (P.effective w D H z V) 0) P.Scalar)
    (u : ‖Coordinates.force (P.effective w D H z V) 0‖ ≤ forceLimit w α A γ J B) :
    ∃ y, Basin (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) 3 (P.effective w D H z V) y := by
  obtain ⟨hz,_,v,_⟩ := small_bills bB t
  have hr := free_pos bB w α A γ J
  have le := below_core w α A γ J B
  have q : E + variationBound w α A γ J * freeRadius w α A γ J B ≤
      2*Linearized.gapConstant k B/4 := by linarith only [small,v]
  have d := P.effective_decay s p cells lγ (jetBound w 2) hz e
  have m := d.comparison (lt_min p lγ) (P.effective_decay s p cells lγ (jetBound w 3) hz e)
    b (mul_pos (by norm_num) (Linearized.gapConstant_pos k bB)) hr.le le q frame
  have a (x) (hx : x ∈ closedBall (0 : P.Scalar → ℝ) (freeRadius w α A γ J B)) :=
    d.smooth b ((show ‖x‖ ≤ freeRadius w α A γ J B by rwa [mem_closedBall,dist_zero_right] at hx).trans le)
  have eq := mul_div_cancel_left₀ (Linearized.gapConstant k B) (two_ne_zero (α := ℝ))
  have goal := Coordinates.basin _ m hr a (by rw [eq]; exact cube_limit w α A γ J B)
    (by rw [eq]; exact u)
  rw [eq] at goal
  exact goal

include q₁ q₂ grid hc in
theorem corrected_stationary (t : |z| ≤ zLimit w α A γ J B) :
    ∃ y, Basin (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) 3 (P.effective w D H z 1) y := by
  obtain ⟨hz,eb,_,fb⟩ := small_bills bB t
  have e₁ := Linearized.gapConstant_pos k bB
  exact P.stationary_of_frames s p lγ cells bB e t (trivial_regular w)
    (show |z| * errorBound w α A ≤ 3*Linearized.gapConstant k B/8 by linarith only [eb,e₁])
    (P.trivialFrames s p lγ q₁ q₂ grid hc cells bB hz e w _)
    ((P.corrected_force s p lγ cells hz e w).trans
      (fb.trans (half_le_self (limit_pos bB w α A γ J).le)))

end KSVacuum.Haar.Forest.Rect.Mesh
