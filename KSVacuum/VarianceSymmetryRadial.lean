import KSVacuum.VarianceSymmetryTransport
import KSVacuum.MorseWell

/-!
# Conjugacy of the averaged Hessian on a neighbourhood of the stationary point
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Hessian.Coordinates
variable {I : Type} [Fintype I] {T : (I → ℝ) →L[ℝ] (I → ℝ)}
open Matrix Hessian
open scoped MatrixOrder
variable {A B : Mat I} {f g : (I → ℝ) → ℝ} {x : I → ℝ}
variable {R α c M V L : ℝ} {k : ℕ} {G : Hessian.Grid I}
  (q : Well G α c M V R L k g) (r : 0 < R)
  (e : Hessian.Coordinates.point R g = T (Hessian.Coordinates.point R f)) (h : f =ᶠ[𝓝 (Hessian.Coordinates.point R f)] g ∘ T)

theorem radial_near {P : (I → ℝ) → Prop} (v : ∀ᶠ x in 𝓝 (0 : I → ℝ), P x) :
    ∀ᶠ x in 𝓝 (0 : I → ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1, P (t • x) := by
  obtain ⟨ε,b,a⟩ := Metric.eventually_nhds_iff.mp v
  filter_upwards [ball_mem_nhds (0 : I → ℝ) b] with x hx
  intro t ht
  exact a ((convex_ball (0 : I → ℝ) ε).smul_mem_of_zero_mem (mem_ball_self b) hx ht)

include q r e h

theorem shifted_hessian :
    ∀ᶠ x in 𝓝 (0 : I → ℝ), matrix f (Hessian.Coordinates.point R f + x) =
      (frameMatrix T)ᴴ * matrix g (Hessian.Coordinates.point R g + T x) * frameMatrix T := by
  have d : Tendsto (fun x => Hessian.Coordinates.point R f + x) (𝓝 (0 : I → ℝ)) (𝓝 (Hessian.Coordinates.point R f)) := by
    have u : Continuous (fun x => Hessian.Coordinates.point R f + x) := by fun_prop
    simpa only [add_zero] using u.tendsto 0
  have b : Tendsto T (𝓝 0) (𝓝 0) := by simpa using T.continuous.tendsto 0
  filter_upwards [d.eventually h.eventually_nhds,b.eventually
    (closedBall_mem_nhds (0 : I → ℝ) (half_pos r))] with x hx a
  have w := q.smooth _ (in_cube q.half a)
  rw [e,← map_add] at w ⊢
  exact frame_hessian T hx w

theorem averaged_hessian :
    ∀ᶠ x in 𝓝 (0 : I → ℝ), averaged R f x =
      (frameMatrix T)ᴴ * averaged R g (T x) * frameMatrix T := by
  have b : Tendsto T (𝓝 0) (𝓝 0) := by simpa using T.continuous.tendsto 0
  filter_upwards [radial_near (shifted_hessian q r e h),b.eventually
    (closedBall_mem_nhds (0 : I → ℝ) (half_pos r))] with x hx a
  apply frame_integral (frameMatrix T) ((q.family.recenter q.half).regular a)
  intro t ht
  simp only [weighted,hx t ht,map_smul,Matrix.mul_smul,Matrix.smul_mul]

theorem forward_frame [DecidableEq I] (d : Orthogonal T) :
    T ∘ chart (averaged R f) =ᶠ[𝓝 0] chart (averaged R g) ∘ T := by
  have b : Tendsto T (𝓝 0) (𝓝 0) := by simpa using T.continuous.tendsto 0
  filter_upwards [averaged_hessian q r e h,b.eventually
    (closedBall_mem_nhds (0 : I → ℝ) (half_pos r))] with x hx a
  exact d.root_action (q.averaged_family.definite a) hx x

end KSVacuum.Perturbed.Variance
