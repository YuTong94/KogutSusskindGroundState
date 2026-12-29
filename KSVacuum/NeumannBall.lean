import KSVacuum.NeumannPresentation

/-!
# Centers, margins and strict readouts from scalar cube inclusions
-/

noncomputable section
open Filter Topology Metric
open scoped Classical ContDiff NNReal
namespace KSVacuum.Neumann

open Hessian Hessian.Coordinates
variable {I : Type} [Fintype I] [DecidableEq I] {R : ℝ} {f : (I → ℝ) → ℝ}
variable {B : Box I} {P : Potential I} {x : I → ℝ} {a u : ℝ} {S : Set (I → ℝ)}

omit [DecidableEq I] in
theorem ball_margin (p : 0 ≤ u) (s : closedBall x u ⊆ B.carrier) (i : I) :
    B.lo i + u ≤ x i ∧ x i + u ≤ B.hi i := by
  have in_ball (t : ℝ) (h : |t| ≤ u) : (fun j => x j + t) ∈ closedBall x u := by
    rw [mem_closedBall,dist_eq_norm_sub]
    apply (pi_norm_le_iff_of_nonneg p).mpr
    intro j
    simpa only [Pi.sub_apply,add_sub_cancel_left,Real.norm_eq_abs] using h
  have l := (s (in_ball (-u) (by rw [abs_neg,abs_of_nonneg p]))).1 i
  change B.lo i ≤ x i + -u at l
  exact ⟨by linarith only [l],(s (in_ball u (abs_of_nonneg p).le)).2 i⟩

omit [DecidableEq I] in
theorem ball_window (p : 0 ≤ u) (s : closedBall x u ⊆ S) :
    window x u Set.univ ⊆ S := by
  rw [window_norm x p]
  exact fun y hy => s (mem_closedBall.mpr (by rw [dist_eq_norm_sub]; exact hy))

theorem source_ball (v : Center B P x) (c : x ∈ S)
    (s : S ⊆ closedBall 0 a) (h : 2*a ≤ u) {J : Type} (ι : J → I) :
    Source B P S ι u := by
  refine ⟨x,v,?_⟩
  intro y t _ i
  have b : ‖y-x‖ ≤ u := by
    rw [← dist_eq_norm_sub]
    exact (dist_triangle_right y x 0).trans ((add_le_add (mem_closedBall.mp (s t))
      (mem_closedBall.mp (s c))).trans (by rwa [← two_mul]))
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using (norm_le_pi_norm (y-x) (ι i)).trans b

end KSVacuum.Neumann
