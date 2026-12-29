import KSVacuum.RectHessianStationary

/-!
# One common cube for the entire classical interpolation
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
attribute [local irreducible] totalCost supplementCost

variable (hσ : |σ| ≤ 1)
include s p lγ cells hσ

theorem classical_uniform (w : Window k) (r : ℕ) [NeZero r] :
    P.Decays w r (min α γ) (actionBound w r α A γ J) (P.classical w D H σ) := by
  have t := P.classical_decay s p cells lγ (jetBound w r) hσ
  have z := (P.supplement_decay s p (jetBound w r) (z := 0) (by simp)).nonneg
  unfold actionBound totalCost
  exact t.mono le_rfl (le_add_of_nonneg_right z)

def classicalComparison
    (b : Curvature V w.parent) {E : ℝ} (small : E ≤ 3*Linearized.gapConstant k B/8)
    (frame : Frames P.scalarGrid
      (width k (min α γ) (2*Linearized.gapConstant k B) (actionBound w 2 α A γ J))
      (2*Linearized.gapConstant k B) E (matrix (P.classical w D H σ V) 0) P.Scalar) :
    Comparison P.scalarGrid (2*min α γ) (2*Linearized.gapConstant k B)
      (rowCost w α A γ J) (multiplicity k*8) 3 (freeRadius w α A γ J B)
      (variationBound w α A γ J) (matrix (P.classical w D H σ V)) P.Scalar := by
  have v := (small_bills bB (z := 0) (w := w) (α := α) (A := A) (γ := γ) (J := J)
    (by rw [abs_zero]; exact (z_pos bB w α A γ J).le)).2.2.1
  exact (P.classical_uniform s p lγ cells hσ w 2).comparison (lt_min p lγ)
    (P.classical_uniform s p lγ cells hσ w 3) b
    (mul_pos (by norm_num) (Linearized.gapConstant_pos k bB))
    (free_pos bB w α A γ J).le (below_core w α A γ J B)
    (show E + variationBound w α A γ J * freeRadius w α A γ J B ≤
      2*Linearized.gapConstant k B/4 by linarith only [small,v]) frame

include bB in
theorem classical_stationary_of_frames
    (b : Curvature V w.parent) {E : ℝ} (small : E ≤ 3*Linearized.gapConstant k B/8)
    (frame : Frames P.scalarGrid
      (width k (min α γ) (2*Linearized.gapConstant k B) (actionBound w 2 α A γ J))
      (2*Linearized.gapConstant k B) E (matrix (P.classical w D H σ V) 0) P.Scalar)
    (u : ‖Coordinates.force (P.classical w D H σ V) 0‖ ≤ forceLimit w α A γ J B) :
    ∃ y, Basin (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) 3 (P.classical w D H σ V) y := by
  have m := P.classicalComparison s p lγ cells bB hσ b small frame
  have d := P.classical_uniform s p lγ cells hσ w 2
  have a (x) (hx : x ∈ closedBall (0 : P.Scalar → ℝ) (freeRadius w α A γ J B)) :=
    d.smooth b ((show ‖x‖ ≤ freeRadius w α A γ J B by rwa [mem_closedBall,dist_zero_right] at hx).trans
      (below_core w α A γ J B))
  have eq := mul_div_cancel_left₀ (Linearized.gapConstant k B) (two_ne_zero (α := ℝ))
  have goal := Coordinates.basin _ m (free_pos bB w α A γ J) a
    (by rw [eq]; exact cube_limit w α A γ J B) (by rw [eq]; exact u)
  rw [eq] at goal
  exact goal

include q₁ q₂ grid hc bB in
theorem classical_stationary (w : Window k) :
    Basin (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) 3 (P.classical w D H σ 1) 0 := by
  have gap := Linearized.gapConstant_pos k bB
  have zero := P.flat_force s p lγ w cells σ
  have h := P.flat_lower s p lγ w q₁ q₂ grid hc cells bB σ
  obtain ⟨y,hy⟩ := P.classical_stationary_of_frames s p lγ cells bB hσ (trivial_regular w)
    (E := 0) (by positivity) (P.constantFrame _ h (by
      rw [sub_self]
      exact ⟨fun _ => by simp,fun _ => by simp⟩))
    (by rw [zero,norm_zero]; exact (limit_pos bB w α A γ J).le)
  have e := hy.2.2.2.1 _ (mem_closedBall_self (free_pos bB w α A γ J).le) zero
  rwa [e]

end KSVacuum.Haar.Forest.Rect.Mesh
