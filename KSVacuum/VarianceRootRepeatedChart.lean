import KSVacuum.VarianceRootMorse
import KSVacuum.CoverKernelRepeatWell

/-!
# Exact repetition through the averaged Hessian and the forward chart Jacobian
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Hessian.Cover Matrix
open scoped MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℝ} {k n : ℕ}
  {G : Hessian.Grid I} {H : Hessian.Grid J}
  {Q : (I → ℝ) → Mat I} {U : (J → ℝ) → Mat J}
  {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ} {ρ : J → I}
  {α β B C V c M L R t P : ℝ}
  (a : Well G α c M V R L k f) (b : Well H α c M V R L k g)
  (r : 0 < R) (s : R ≤ cubeSize V α c M L k) (p : 0 < β)
  (u : ∀ x ∈ closedBall 0 R, Spatial G β 11 B x f)
  (w : ∀ x ∈ closedBall 0 R, Spatial H β 11 B x g)
  (e : Coordinates.point R g = Coordinates.point R f ∘ ρ)
  (h : ∀ x ∈ ball 0 R, Intertwines ρ (Coordinates.matrix f x) (Coordinates.matrix g (x ∘ ρ)))
  (d : Apart ρ H P) (hx : x ∈ ball 0 (R/2))

theorem norm_copy (ρ : J → I) (x : I → ℝ) : ‖x ∘ ρ‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x (ρ i)

theorem repeated_inside (ρ : J → I) (h : x ∈ ball 0 R) : x ∘ ρ ∈ ball 0 R :=
  mem_ball_zero_iff.mpr ((norm_copy ρ x).trans_lt (mem_ball_zero_iff.mp h))

include a b e h hx

theorem repeated_average :
    Intertwines ρ (averaged R f x) (averaged R g (x ∘ ρ)) := by
  have z := (a.family.recenter a.half).regular (ball_subset_closedBall hx)
  have z' := (b.family.recenter b.half).regular (ball_subset_closedBall (repeated_inside ρ hx))
  refine Intertwines.integrate z z' fun t ht => ?_
  have i : Coordinates.point R f + t • x ∈ ball 0 R := by
    have l := (convex_ball (0 : I → ℝ) (R/2)).smul_mem_of_zero_mem
      (mem_ball_self (((norm_nonneg x).trans_lt (mem_ball_zero_iff.mp hx)))) hx ht
    exact mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt
      ((add_lt_add_of_le_of_lt a.half (mem_ball_zero_iff.mp l)).trans_eq (add_halves R)))
  rw [weighted,weighted,e]
  exact (h _ i).smul _

variable [DecidableEq I] [DecidableEq J]

theorem repeated_chart :
    chart (averaged R g) (x ∘ ρ) = chart (averaged R f) x ∘ ρ :=
  (repeated_average a b e h hx).root (a.averaged_family.definite (ball_subset_closedBall hx))
    (b.averaged_family.definite (ball_subset_closedBall (repeated_inside ρ hx))) x

include u w in
theorem repeated_jacD :
    Intertwines ρ (jacD (chart (averaged R f)) x)
      (jacD (chart (averaged R g)) (x ∘ ρ)) := by
  have v : chart (averaged R g) ∘ Cover.copy ρ =ᶠ[𝓝 x] Cover.copy ρ ∘ chart (averaged R f) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact repeated_chart a b e h hy
  have t := (a.forward_smooth (fun _ hy => (u _ hy).smooth) x hx).differentiableAt (by simp)
  have t' := (b.forward_smooth (fun _ hy => (w _ hy).smooth) (x ∘ ρ)
    (repeated_inside ρ hx)).differentiableAt (by simp)
  have y := t'.hasFDerivAt.comp x (Cover.copy ρ).hasFDerivAt
  have y' := (Cover.copy ρ).hasFDerivAt.comp x t.hasFDerivAt
  have z := y.unique (y'.congr_of_eventuallyEq v)
  intro l
  rw [← linear_apply,← linear_apply,jacD_linear,jacD_linear]
  exact DFunLike.congr_fun z l

end KSVacuum.Perturbed.Variance.Roots
