import KSVacuum.MicroLocalRoom
import KSVacuum.MicroLocalFunctional
import KSVacuum.MicroTransportSmooth

/-!
# Preservation of exponential locality under all positive-order transport integrals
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

def nextChange (r m z p C : ℝ) := (C + 2*C/margin r m z * (2*r))/p

def chargeNext (r m z p C : ℝ) (j : ℕ) := ‖rowL j‖ * max C (nextChange r m z p C)

include b d

theorem transported_change {n : ℕ} (hx : Box r k x) (hy : Box r k y)
    (w : Agree a n x y) (t : I) :
    ‖transported r f x t - transported r f y t‖ ≤ nextChange r m z p C*p^n := by
  rw [transported_apply (b.source d hx),transported_apply (b.source d hy)]
  have v := near_track b.small (hx.admissible b.inner b.small)
    (hy.admissible b.inner b.small) b.fast w t
  have j := d.nearby b.small b.three ((b.fit hx t).mono b.small b.two.le)
    ((b.fit hy t).mono b.small b.two.le) v
  rw [← mul_assoc (2*C/margin r m z),← add_mul] at j
  have := d.nonneg
  have := b.small.pos
  have := margin_pos b.small b.three
  exact j.trans (b.scale (by positivity) n)

theorem tame_next (j : ℕ) :
    Tame r k p a (chargeNext r m z p C j) (nextCoeff r j f) := by
  apply functional (rowL j) (P := transported r f) d.nonneg b.rate.pos
    (D := nextChange r m z p C)
  · intro x h
    exact nextCoeff_smooth b.small (h.admissible b.inner b.small) (b.source d h) j
  · intro x h t
    rw [transported_apply (b.source d h)]
    exact d.size ((b.fit h t).mono b.small (b.two.trans b.three).le)
  exact fun _ _ _ hx hy w t => transported_change b d hx hy w t

end KSVacuum.Physical.MicroEuler.Locality
