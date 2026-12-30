import KSVacuum.WeakQuotientStraight

/-!
# Exact row formulas for the free Hessian injection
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

omit [NeZero N] [NeZero d] in
theorem output_zero : output q 0 = 0 :=
  left_eq_add.mp (show output q 0 = output q 0 + output q 0 by rw [← output_add,add_zero])

omit [NeZero d] in
theorem place_zero : h.crossing.place d (0 : Circle.Data M S) = 0 :=
  left_eq_add.mp (show h.crossing.place d (0 : Circle.Data M S) = h.crossing.place d 0 +
    h.crossing.place d 0 by rw [← h.crossing.place_add,add_zero])

theorem reference_zero : (h.blockData τ R q label m).reference 0 = 0 := by
  change ((h.chart τ R q).normalize (h.crossing.place d (output q 0))).2.2 = _
  have u : (h.chart τ R q).normalize 0 = 0 :=
    left_eq_add.mp (show (h.chart τ R q).normalize 0 = (h.chart τ R q).normalize 0 +
      (h.chart τ R q).normalize 0 by rw [← ForestChart.normalize_add,add_zero])
  rw [output_zero,h.place_zero,u]
  rfl

/-- The six reserved links in each colour and local star frame, as
a function of the remaining, unreserved link values. -/
def compensator (z : K → ℝ) :=
  let b := h.blockData τ R q label m
  (solve P.Star d (NeZero.pos d)).symm (-b.lower (b.free.symm z))

theorem kernel_rows (z : K → ℝ) :
    Labels.label h.indices ((h.blockData τ R q label m).U d (NeZero.pos d) z) =
      (0,q.change.symm (h.compensator τ R q label m z),
        (h.blockData τ R q label m).free.symm z) := by
  let b := h.blockData τ R q label m
  have e := b.U_slots d (NeZero.pos d) (output_zero q) (h.reference_zero τ R q label m) z
  change (h.chart τ R q).normalize _ = _ at e
  rw [h.forest_rows τ R q _ (congrArg Prod.fst e),e]
  rfl

theorem kernel_inject (z : K → ℝ) (j : K) :
    (h.blockData τ R q label m).U d (NeZero.pos d) z (h.indices (.inr (.inr (label j)))) =
      z j := by
  let t := h.kernel_rows τ R q label m z
  have e := congrFun (congrArg Prod.snd (congrArg Prod.snd t)) (label j)
  exact e.trans (MeasurableEquiv.piCongrLeft_apply_apply label (β := fun _ => ℝ) z j)

end Aligned

end KSVacuum.QuotientVolume.Torus
