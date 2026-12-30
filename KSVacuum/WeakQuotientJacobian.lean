import KSVacuum.WeakQuotientAdapted

/-!
# Jacobian of the angular section with the forest-fixed linear reference
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Interval.Anchors

open Haar KSVacuum.QuotientVolume.Circle
open scoped ENNReal
variable {N M S d : ℕ} {hn : 0 < N} {hm : 0 < M} {a : Anchors hn hm}
    {I J Z : Type} [Fintype I] [Fintype J] [MeasureSpace Z]
    {hd : 0 < d} {τ : Fin S → Fin S} {R : Twist S} {w : a.Crossings}
    {b : Block.Data I J (a.Lost S d → ℝ) (Data N (S*d)) (Data M S) Z}
    {read : Data N (S*d) → Data M S}

namespace Adapted

def adjustment (w : a.Crossings) (τ : Fin S → Fin S) (R : Twist S)
    (b : Block.Data I J (a.Lost S d → ℝ) (Data N (S*d)) (Data M S) Z)
    (g : P M S) := (b.forest (w.place d (Circle.shift hm τ R g))).1

theorem adjustment_meas (w : a.Crossings) (τ : Fin S → Fin S) (R : Twist S)
    (b : Block.Data I J (a.Lost S d → ℝ) (Data N (S*d)) (Data M S) Z) :
    Measurable (adjustment w τ R b) :=
  b.forest.measurable.fst.comp ((w.place_meas S d).comp (shift_meas τ R))

variable (h : Adapted w hd τ R b read)

include h in
theorem compatible :
    Compatible hn hm (advance hd τ) (rotate R d) τ R
      (b.block d hd) (a.changed hd (adjustment_meas w τ R b)) := by
  intro x u
  rw [h.block,h.block,a.changed_apply,h.readout,w.place_add,w.redundant hd,
    h.forest_add,h.forest_add,h.potential,h.forest_add]
  simp only [Prod.fst_add,Prod.snd_add,zero_add,adjustment]
  rw [add_comm (b.forest x).1,add_sub_add_right_eq_sub]

def split : Angles hn (S*d) ≃ᵐ Angles hm S × Z := h.compatible.split

theorem split_apply (z : Angles hn (S*d)) :
    h.split z =
      let x := representative hn z
      let y := read x
      ((sections hm τ R y).2,b.free ((b.forest x).2.2 -
        (b.forest (w.place d y)).2.2)) := by
  rw [split,h.compatible.split_apply,h.block]

theorem law [SFinite (volume : Measure Z)] :
    MeasurePreserving h.split volume
      (ENNReal.ofReal ((d:ℝ)^(24*Fintype.card I)) • volume.prod volume) :=
  h.compatible.star_law (a.changed_law hd (adjustment_meas w τ R b))

end Adapted

end KSVacuum.QuotientVolume.Interval.Anchors
