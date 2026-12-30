import KSVacuum.WeakQuotientLinear

/-!
# Characterization by internal rows, residual rows and blocked output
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

theorem rows_normalized (A : Circle.Data N (S*d))
    (t : ∀ r : P.Internal, ∀ i : Fin 3, A (rowIndex N (S*d) (P.link r.val,i)) = 0) :
    let b := h.physical Ω label
    (b.forest A).1 = 0 ∧ ∀ u : K, b.free (b.forest A).2.2 u =
      A (rowIndex N (S*d) ((label u).1.val.val,(label u).2)) := by
  let f := h.chart (finRotate S) (seamAction Ω) (Clock.frames P Ω)
  have v : (f.layout A).1 = 0 := funext fun u => t (h.nodes u).1 (h.nodes u).2
  have p : (f.normalize A).1 = 0 := by
    change f.branch.rowsEquiv.symm (f.layout A).1 = _
    exact f.branch.rowsEquiv.symm_apply_eq.mpr
      (v.trans (map_zero f.branch.matrix).symm)
  refine ⟨p,fun u => ?_⟩
  change (f.normalize A).2.2 (label u) = _
  have w : f.layout A = f.normalize A := h.forest_zero _ _ _ A p
  rw [← w]
  rfl

include clock in
theorem U_unique (A : Circle.Data N (S*d)) (z : K → ℝ)
    (t : ∀ r : P.Internal, ∀ i : Fin 3, A (rowIndex N (S*d) (P.link r.val,i)) = 0)
    (r : ∀ u : K, A (rowIndex N (S*d) ((label u).1.val.val,(label u).2)) = z u)
    (w : readCircle P Ω A = 0) :
    A = (h.physical Ω label).U d (NeZero.pos d) z := by
  let b := h.physical Ω label
  let a := h.actual Ω label clock
  have u : b.forest 0 = 0 := by
    have v := a.forest_add 0 0
    rw [add_zero] at v
    exact left_eq_add.mp v
  obtain ⟨v,j⟩ := h.rows_normalized Ω label A t
  apply (b.block d (NeZero.pos d)).injective
  rw [Block.Data.U,b.restore_block,a.block,v,w,h.place_zero,u,Prod.snd_zero,Prod.snd_zero,sub_zero]
  exact Prod.ext rfl (Prod.ext rfl (funext fun i => (j i).trans (r i)))

end Aligned

end KSVacuum.QuotientVolume.Torus
