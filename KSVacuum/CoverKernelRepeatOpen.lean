import KSVacuum.CoverKernelRepeatWell

/-!
# Force transfer on the whole well gives Hessian transfer at every interior point
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Filter Topology Metric Coordinates
variable {I J : Type} [Fintype I] [Fintype J]
    {G : Grid I} {H : Grid J} {α c M V R L : ℝ} {s : ℕ}
    {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ} {p : J → I}

theorem copy_hessian_at (a : Well G α c M V R L s f) (b : Well H α c M V R L s g)
    (e : ∀ x : I → ℝ, x ∈ closedBall 0 R → Coordinates.force g (x ∘ p) = Coordinates.force f x ∘ p)
    (x : I → ℝ) (t : x ∈ ball 0 R) :
    Intertwines p (Coordinates.matrix f x) (Coordinates.matrix g (x ∘ p)) := by
  have v : Coordinates.force g ∘ copy p =ᶠ[𝓝 x] copy p ∘ Coordinates.force f := by
    filter_upwards [isOpen_ball.mem_nhds t] with y hy
    exact e _ (ball_subset_closedBall hy)
  have m := ball_subset_closedBall t
  have s := (b.derivative _ (copy_closed p m)).comp x (copy p).hasFDerivAt
  have u := (copy p).hasFDerivAt.comp x (a.derivative _ m)
  have z := s.unique (u.congr_of_eventuallyEq v)
  exact fun w => DFunLike.congr_fun z w

end KSVacuum.Hessian.Cover
