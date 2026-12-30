import KSVacuum.WeakQuotientAligned

/-!
# Alignment from exact clock knots and the first spatial origins
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Physical.PW.Micro KSVacuum.QuotientVolume.Interval
open Fin.CommRing
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
    {P : Rect.Mesh d N N (S*d) M M S}

omit [NeZero N] [NeZero d] in
theorem aligned_of_knots
    (e : P.east.axis.t 0 = 0) (n : P.north.axis.t 0 = 0)
    (t : ∀ j : ℤ, P.time.axis.t j = j*d) : Aligned P where
  east := by
    have q := P.east.base_cast 0
    simpa [e] using q
  north := by
    have q := P.north.base_cast 0
    simpa [n] using q
  clock j := by
    have q := P.time.base_cast j.val
    rw [fin_cast]
    simpa [t,mul_comm] using q

end KSVacuum.QuotientVolume.Torus
