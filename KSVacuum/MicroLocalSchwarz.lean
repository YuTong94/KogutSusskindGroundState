import KSVacuum.MicroLocalTame
import Mathlib.Analysis.Complex.Schwarz

/-!
# Dimension-free Lipschitz estimates on inner domains by the Schwarz lemma
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}

theorem Box.inside (b : Box r k x) (s : Small r) (u : k < l)
    (h : y ∈ ball x (margin r k l)) : Box r l y := by
  rw [mem_ball,dist_eq_norm_sub] at h
  have t := b.perturb s u h.le
  rwa [show x+(y-x) = y by abel] at t

theorem Box.neighborhood (b : Box r k x) (s : Small r) (u : k < l) :
    ∀ᶠ y in 𝓝 x, Box r l y :=
  by
    filter_upwards [ball_mem_nhds x (margin_pos s u)] with z hz
    exact b.inside s u hz

theorem Tame.lipschitz (d : Tame r l q a C f) (s : Small r) (u : k < l)
    (b : Box r k x) (c : Box r k y) :
    ‖f x-f y‖ ≤ 2*C / margin r k l * ‖x-y‖ := by
  have h := margin_pos s u
  have t (z : Input N M) (hz : Box r l z) : ‖f z-f y‖ ≤ 2*C :=
    (norm_sub_le ..).trans (by rw [two_mul]; exact add_le_add (d.size hz) (d.size (c.mono s u.le)))
  by_cases v : x ∈ ball y (margin r k l)
  · have w : DifferentiableOn ℂ f (ball y (margin r k l)) := fun _ e =>
      ((d.smooth (c.inside s u e)).differentiableAt (by simp)).differentiableWithinAt
    have m : Set.MapsTo f (ball y (margin r k l)) (closedBall (f y) (2*C)) := by
      intro z hz
      rw [mem_closedBall,dist_eq_norm_sub]
      exact t z (c.inside s u hz)
    simpa only [dist_eq_norm_sub] using Complex.dist_le_div_mul_dist_of_mapsTo_ball w m v
  rw [mem_ball,dist_eq_norm_sub,not_lt] at v
  exact (t x (b.mono s u.le)).trans
    ((div_mul_cancel₀ (2*C) h.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left v (div_nonneg (by linarith [d.nonneg]) h.le)))

end KSVacuum.Physical.MicroEuler.Locality
