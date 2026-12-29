import KSVacuum.VarianceSymmetryLog
import KSVacuum.VarianceSymmetryInverse
import KSVacuum.VarianceRootDiagonal

/-!
# Intertwining the full Jacobian and the rooted colour log traces along the averaged chart
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Roots Matrix Hessian Hessian.Coordinates
section
variable {I : Type} [Fintype I] [DecidableEq I] {T : (I → ℝ) →L[ℝ] (I → ℝ)}
  {F H : (I → ℝ) → I → ℝ} {x : I → ℝ}

theorem Orthogonal.jacD_frame (d : Orthogonal T) (a : DifferentiableAt ℝ F x)
    (b : DifferentiableAt ℝ H (T x)) (e : T ∘ F =ᶠ[𝓝 x] H ∘ T) :
    jacD F x = (frameMatrix T)ᴴ * jacD H (T x) * frameMatrix T := by
  have q := e.fderiv_eq (𝕜 := ℝ)
  rw [(T.hasFDerivAt.comp x a.hasFDerivAt).fderiv,
    (b.hasFDerivAt.comp x T.hasFDerivAt).fderiv] at q
  apply Matrix.mulVec_injective
  funext v
  have l : T (fderiv ℝ F x v) = fderiv ℝ H (T x) (T v) :=
    congrArg (fun U : (I → ℝ) →L[ℝ] (I → ℝ) => U v) q
  rw [← mulVec_mulVec,← mulVec_mulVec,frame_action,adjoint_action,
    ← linear_apply (jacD F x),← linear_apply (jacD H (T x)),jacD_linear,jacD_linear,
    ← l,d.left_inverse]

end

open Matrix Hessian Hessian.Coordinates Radial
variable {I : Type} [Fintype I] [DecidableEq I] (A : I → Triple →L[ℝ] Triple)
  {f g : Space I → ℝ} {R α c M V L : ℝ} {k : ℕ} {G : Hessian.Grid (I × Fin 3)}
  (p : Well G α c M V R L k f) (q : Well G α c M V R L k g)
  (r : 0 < R) (b : R ≤ cubeSize V α c M L k)
  (hf : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ f x)
  (hg : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ g x)
  (e : Hessian.Coordinates.point R g = blocks A (Hessian.Coordinates.point R f)) (h : f =ᶠ[𝓝 (Hessian.Coordinates.point R f)] g ∘ blocks A)
  (a : ∀ i, Orthogonal (A i))

include p q r b hf hg e h a

theorem diagonal_germ (i : I) :
    (fun x => ∑ c, chartEntry (averaged R f) (i,c) x) =ᶠ[𝓝 0]
      (fun x => ∑ c, chartEntry (averaged R g) (i,c) x) ∘ blocks A := by
  have d := blocks_orthogonal A a
  have l : Tendsto (blocks A) (𝓝 0) (𝓝 0) := by simpa using (blocks A).continuous.tendsto 0
  have v := ball_mem_nhds (0 : Space I) (half_pos r)
  filter_upwards [(forward_frame q r e h d).eventually_nhds,v,l.eventually v,
    averaged_hessian q r e h] with x w m n u
  have f₀ := (p.forward_smooth hf x m).differentiableAt (by simp)
  have g₀ := (q.forward_smooth hg _ n).differentiableAt (by simp)
  have j := d.jacD_frame f₀ g₀ w
  have y := q.averaged_family
  simp only [Function.comp_apply,chartEntry,u,j]
  exact blocks_diagonalLog A a (y.definite (ball_subset_closedBall n))
    (fun t ht => unit_of_lower (blend_lower y (contractions r.le b).2 n g₀ ht)) i

end KSVacuum.Perturbed.Variance
