import KSVacuum.VarianceSymmetryRadial
import KSVacuum.VarianceSymmetryChange
import KSVacuum.MorseSource

/-!
# Gauge transport of the selected inverse field and its logarithmic density
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Matrix Hessian Hessian.Coordinates Radial
variable {I : Type} [Fintype I] [DecidableEq I] {T : Space I →L[ℝ] Space I}
  {f g : Space I → ℝ} {R α c M V L : ℝ} {k : ℕ} {G : Hessian.Grid (I × Fin 3)}
  (p : Well G α c M V R L k f) (q : Well G α c M V R L k g)
  (r : 0 < R) (b : R ≤ cubeSize V α c M L k)
  (hf : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ f x)
  (hg : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ g x)
  (e : Hessian.Coordinates.point R g = T (Hessian.Coordinates.point R f)) (h : f =ᶠ[𝓝 (Hessian.Coordinates.point R f)] g ∘ T)
  (d : Orthogonal T)

include p r b hf in
theorem stationary_inverse :
    Tendsto (inverseField R f) (𝓝 0) (𝓝 0) ∧
      chart (averaged R f) '' closedBall 0 (R/2) ∈ 𝓝 0 := by
  have a := p.averaged_family.inverse (contractions r.le b).2
  exact tendsto_back (closedBall_mem_nhds 0 (half_pos r)) a.1 (chart_zero _)
    (p.forward_smooth hf _ (mem_ball_self (half_pos r))) a.2.2

include p q r hf e h d

include b in
theorem inverse_germ :
    T ∘ inverseField R f =ᶠ[𝓝 0] inverseField R g ∘ T := by
  have a := stationary_inverse p r b hf
  have l := (contractions r.le b).2
  exact frame_inverse (closedBall_mem_nhds 0 (half_pos r))
    (p.averaged_family.inverse l).1 (q.averaged_family.inverse l).1 a.1 a.2
    (forward_frame q r e h d)

include hg in
theorem log_germ : forwardLog R f =ᶠ[𝓝 0] forwardLog R g ∘ T := by
  have t : Tendsto T (𝓝 0) (𝓝 0) := by simpa using T.continuous.tendsto 0
  have a := ball_mem_nhds (0 : Space I) (half_pos r)
  filter_upwards [(forward_frame q r e h d).eventually_nhds,a,t.eventually a] with x v m n
  have l := intertwining_det d.determinant_ne
    ((p.forward_smooth hf x m).differentiableAt (by simp))
    ((q.forward_smooth hg (T x) n).differentiableAt (by simp)) v
  rw [Function.comp_apply,forwardLog,forwardLog,l]

end KSVacuum.Perturbed.Variance
