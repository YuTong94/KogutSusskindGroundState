import KSVacuum.WeakQuotientPhysical
import KSVacuum.WeakMaxwellCovariance

/-!
# The actual Lebesgue law at fixed temporal closure
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Physical.PW.Micro KSVacuum.QuotientVolume.Interval
open Fin.CommRing
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
    {P : Rect.Mesh d N N (S*d) M M S}

namespace Aligned
open KSVacuum.QuotientVolume.Star
open Rect.TreeChart.Twisted
variable (h : Aligned P) (Ω : GroupQ) {K : Type} [Fintype K] (label : K ≃ FreeSlots P)

variable (clock : ∀ i : ℤ, P.time.axis.t i = i*d)

include clock in
theorem actual : Anchors.Adapted h.crossing (NeZero.pos d) (finRotate S) (seamAction Ω)
    (h.physical Ω label) (readCircle P Ω) :=
  h.physical_adapted Ω label clock (h.readCircle_shift Ω clock)

/-- The explicit fixed-closure quotient isomorphism. -/
def quotient : Circle.Angles (NeZero.pos N) (S*d) ≃ᵐ Circle.Angles (NeZero.pos M) S × (K → ℝ) :=
  (h.actual Ω label clock).split

theorem quotient_law :
    MeasurePreserving (h.quotient Ω label clock) volume
      (ENNReal.ofReal ((d:ℝ)^(24*Fintype.card P.Star)) • volume.prod volume) :=
  (h.actual Ω label clock).law

theorem quotient_first (z : Circle.Angles (NeZero.pos N) (S*d)) :
    (h.quotient Ω label clock z).1 =
      (Circle.sections (NeZero.pos M) (finRotate S) (seamAction Ω)
        (readCircle P Ω (Circle.representative (NeZero.pos N) z))).2 :=
  by rw [quotient,(h.actual Ω label clock).split_apply]

theorem quotient_inverse (y : Circle.Angles (NeZero.pos M) S) (z : K → ℝ) :
    let b := h.physical Ω label
    (h.quotient Ω label clock).symm (y,z) =
      (Circle.sections (NeZero.pos N) (finRotate (S*d)) (seamAction Ω)
        (b.L d (NeZero.pos d) (Circle.representative (NeZero.pos M) y) +
         b.U d (NeZero.pos d) z)).2 := by
  let a := h.actual Ω label clock
  dsimp only
  rw [quotient,a.lift,a.restore_sum (h.free_add Ω label),advance_cycle,rotate_cycle]

end Aligned

end KSVacuum.QuotientVolume.Torus
