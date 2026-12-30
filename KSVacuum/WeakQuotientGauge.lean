import KSVacuum.WeakQuotientResolve
import KSVacuum.WeakQuotientPhysicalRead

/-!
# The telescoping readout suffices for both gauge conditions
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
variable (h : Aligned P) (τ : Fin S → Fin S) (R : Circle.Twist S) (q : Frames P.Star)
    {K : Type} [Fintype K] (label : K ≃ FreeSlots P)
    {read : Circle.Data N (S*d) → Circle.Data M S} (m : Measurable read)

theorem gradient_zero :
    h.anchors.gradient (NeZero.pos d) τ R 0 = 0 :=
  map_zero (h.anchors.incidence (NeZero.pos d) τ R)

variable (add : ∀ x y, read (x+y) = read x + read y)
    (cov : ∀ u, read (Circle.shift (NeZero.pos N) (advance (NeZero.pos d) τ)
      (rotate R d) u) = Circle.shift (NeZero.pos M) τ R
        (h.anchors.factor S (NeZero.pos d) u).2)

include cov add in
theorem telescoped (x : h.anchors.Lost S d → ℝ) (g : Circle.Parameters M S) :
    read (h.anchors.gradient (NeZero.pos d) τ R x) +
      read (h.crossing.place d (Circle.shift (NeZero.pos M) τ R g)) =
      Circle.shift (NeZero.pos M) τ R g := by
  obtain ⟨u,e⟩ := (h.anchors.factor S (NeZero.pos d)).surjective (x,g)
  have t := cov u
  rw [h.crossing.redundant (NeZero.pos d),add,e] at t
  exact t

include cov add in
theorem ref_cov (g : Circle.Parameters M S) :
    read (h.crossing.place d (Circle.shift (NeZero.pos M) τ R g)) =
      Circle.shift (NeZero.pos M) τ R g := by
  have t := h.telescoped τ R add cov 0 g
  have p : read 0 = 0 := left_eq_add.mp (show read 0 = read 0 + read 0 by rw [← add,add_zero])
  rwa [gradient_zero,p,zero_add] at t

include cov add in
theorem internal_cov (x : h.anchors.Lost S d → ℝ) :
    read (h.anchors.gradient (NeZero.pos d) τ R x) = 0 := by
  have t := h.telescoped τ R add cov x 0
  rw [h.ref_cov τ R add cov] at t
  exact add_right_cancel (t.trans (zero_add _).symm)

end Aligned

end KSVacuum.QuotientVolume.Torus
