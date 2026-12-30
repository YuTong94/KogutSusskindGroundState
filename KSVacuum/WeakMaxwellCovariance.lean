import KSVacuum.WeakMaxwellAnchor
import KSVacuum.WeakQuotientPhysicalRead

/-!
# The actual twisted readout descends to the quotient section
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Haar.Forest.Rect.TreeChart.Twisted
open KSVacuum.QuotientVolume.Interval Weak.TerminalChart
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
open Physical.PW.Micro Oscillator.Colour KSVacuum.QuotientVolume.Circle
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable (Ω : GroupQ) (u : Parameters N S)
open Haar.Forest.Rect
variable (t x y : ℤ)
variable {P : Mesh d N N (S*d) M M S} (h : Aligned P)
  (clock : ∀ i : ℤ, P.time.axis.t i = i*d) (w : Parameters N (S*d))

include clock
theorem Aligned.readCircle_shift :
    readCircle P Ω (Circle.shift (NeZero.pos N) (advance (NeZero.pos d) (finRotate S))
        (Interval.rotate (seamAction Ω) d) w) =
      Circle.shift (NeZero.pos M) (finRotate S) (seamAction Ω)
        (h.anchors.factor S (NeZero.pos d) w).2 := by
  rw [advance_cycle,rotate_cycle,readCircle]
  change toCircle (read P Ω (gaugeLinks Ω w)) = _
  rw [TreeChart.Twisted.read,gauge_lift,readCover_difference,h.gauge_match Ω clock w,← gauge_lift,
    restrict_unfold,gaugeLinks,toCircle_from]

end KSVacuum.QuotientVolume.Torus
