import KSVacuum.MicroLocalRoom
import KSVacuum.MicroLocalDirectional

/-!
# Joint complex perturbation of the position and its derivative along the orbit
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
variable {m z : ℝ} (b : Room r k l m z p) (d : Tame r z (faster p) a C f)

def tangentPrice (r l m z C : ℝ) :=
  C + 2*C / margin r m z * (2*r + spanRadius r l m 2 * (2*r))

include b d

theorem perturbed_track {n : ℕ} (hx : Box r k x) (hy : Box r k y) (w : Agree a n x y)
    (t : I) {u : ℂ} (v : ‖u‖ ≤ spanRadius r l m 2) :
    ‖f (track r x t + u • trackSpeed r x t) - f (track r y t + u • trackSpeed r y t)‖ ≤
      tangentPrice r l m z C * (faster p)^(n/2) := by
  have j := near_track b.small (hx.admissible b.inner b.small)
    (hy.admissible b.inner b.small) b.fast w t
  have y' := near_speed b.small (hx.admissible b.inner b.small)
    (hy.admissible b.inner b.small) b.fast w t
  have c := (b.fit hx t).line b.small b.two zero_lt_two (hx.track_velocity b.inner b.small t) v
  have e := (b.fit hy t).line b.small b.two zero_lt_two (hy.track_velocity b.inner b.small t) v
  refine (d.nearby b.small b.three c e (j.line y' v)).trans_eq ?_
  unfold tangentPrice
  ring

theorem along_change {n : ℕ} (hx : Box r k x) (hy : Box r k y) (w : Agree a n x y)
    (t : I) :
    ‖alongD r f x t - alongD r f y t‖ ≤
      tangentPrice r l m z C / spanRadius r l m 2 / p * p^n := by
  have v := spanRadius_pos b.small b.two zero_lt_two
  have u := margin_pos b.small b.three
  have h := d.nonneg
  have j := b.small.pos
  have a (x : Input N M) (k' : Box r k x) (i : ℂ) (e : ‖i‖ ≤ spanRadius r l m 2) :
      ContDiffAt ℂ ∞ f (track r x t + i • trackSpeed r x t) :=
    d.smooth (((b.fit k' t).line b.small b.two zero_lt_two
      (k'.track_velocity b.inner b.small t) e).mono b.small b.three.le)
  rw [alongD_apply (b.source d hx),alongD_apply (b.source d hy)]
  refine (cauchy_two v (a _ hx) (a _ hy) (fun _ e => perturbed_track b d hx hy w t e)).trans ?_
  rw [← div_mul_eq_mul_div]
  exact b.scale (by unfold tangentPrice; positivity) n

end KSVacuum.Physical.MicroEuler.Locality
