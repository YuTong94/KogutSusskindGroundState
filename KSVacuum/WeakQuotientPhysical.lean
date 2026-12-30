import KSVacuum.WeakQuotientGauge
import KSVacuum.WeakQuotientResponse

/-!
# The canonical quotient map for a fixed physical holonomy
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

def physical :
    Block.Data P.Star (FreeSlots P) (h.anchors.Lost S d → ℝ)
      (Circle.Data N (S*d)) (Circle.Data M S) (K → ℝ) :=
  h.blockData (finRotate S) (seamAction Ω) (Clock.frames P Ω)
    label (readCircle_meas P Ω)

theorem free_add (x y : FreeSlots P → ℝ) :
    (h.physical Ω label).free (x+y) =
      (h.physical Ω label).free x + (h.physical Ω label).free y := rfl

theorem physical_adapted (clock : ∀ i : ℤ, P.time.axis.t i = i*d)
    (cov : ∀ u, readCircle P Ω (Circle.shift (NeZero.pos N)
      (advance (NeZero.pos d) (finRotate S)) (rotate (seamAction Ω) d) u) =
        Circle.shift (NeZero.pos M) (finRotate S) (seamAction Ω)
          (h.anchors.factor S (NeZero.pos d) u).2) :
    Anchors.Adapted h.crossing (NeZero.pos d) (finRotate S) (seamAction Ω)
      (h.physical Ω label) (readCircle P Ω) :=
  h.adapted (finRotate S) (seamAction Ω) (Clock.frames P Ω) label (readCircle_meas P Ω)
    (readCircle_add P Ω)
    (h.internal_cov _ _ (readCircle_add P Ω) cov)
    (fun v => h.pure_response _ _ Ω v clock)
    (h.ref_cov _ _ (readCircle_add P Ω) cov)

theorem physical_free (z : K → ℝ) (u : K) :
    (h.physical Ω label).U d (NeZero.pos d) z
      (rowIndex N (S*d) ((label u).1.val.val,(label u).2)) = z u :=
  h.kernel_inject (finRotate S) (seamAction Ω) (Clock.frames P Ω)
    label (readCircle_meas P Ω) z u

end Aligned

end KSVacuum.QuotientVolume.Torus
