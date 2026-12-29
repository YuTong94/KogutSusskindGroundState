import KSVacuum.CoverKernelFiniteLog
import KSVacuum.HessianChartPoint

/-!
# Stationarity and repeated Hessians from the exact force identity
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Filter Topology Metric Coordinates
variable {I J : Type} [Fintype I] [Fintype J]
    {G : Grid I} {H : Grid J} {α c M V R L : ℝ} {s : ℕ}
    {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ} {p : J → I}

def copy (p : J → I) : (I → ℝ) →L[ℝ] (J → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (p i)

theorem copy_closed {v : I → ℝ} (p : J → I) (x : v ∈ closedBall 0 R) :
    copy p v ∈ closedBall 0 R := by
  rw [mem_closedBall_zero_iff] at x ⊢
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans x)).mpr fun i =>
    (norm_le_pi_norm v (p i)).trans x

variable (a : Well G α c M V R L s f) (b : Well H α c M V R L s g)
    (e : ∀ x : I → ℝ, x ∈ closedBall 0 R → Coordinates.force g (x ∘ p) = Coordinates.force f x ∘ p)
include a b e

theorem copy_stationary : Coordinates.point R g = Coordinates.point R f ∘ p := by
  symm
  apply b.identify (copy_closed p a.basin.mem)
  exact (e _ a.basin.mem).trans (by rw [a.stationary]; rfl)

theorem copy_hessian (r : 0 < R) :
    Intertwines p (Coordinates.matrix f (Coordinates.point R f))
      (Coordinates.matrix g (Coordinates.point R g)) := by
  let x := Coordinates.point R f
  have t : x ∈ ball 0 R := mem_ball_zero_iff.mpr (a.half.trans_lt (half_lt_self r))
  have v : Coordinates.force g ∘ copy p =ᶠ[𝓝 x] copy p ∘ Coordinates.force f := by
    filter_upwards [isOpen_ball.mem_nhds t] with y hy
    exact e _ (ball_subset_closedBall hy)
  have s := (b.derivative _ (copy_closed p a.basin.mem)).comp x (copy p).hasFDerivAt
  have u := (copy p).hasFDerivAt.comp x (a.derivative _ a.basin.mem)
  have z := s.unique (u.congr_of_eventuallyEq v)
  rw [copy_stationary a b e]
  exact fun w => DFunLike.congr_fun z w

end KSVacuum.Hessian.Cover
