import KSVacuum.WeakQuotientPlaneBlock
import KSVacuum.WeakQuotientPlanePeriod
import KSVacuum.WeakQuotientActual
import KSVacuum.WeakQuotientScheduled

/-!
# The fixed-closure quotient intertwines every retained spatial period
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep

open KSVacuum.QuotientVolume KSVacuum.QuotientVolume.Torus
variable (s : FreeStep) {k : ℕ}

open TreeChart.Twisted
open Fin.CommRing

def retainedTime (i : Fin (s.parentClock k)) : Fin (s.childClock k) :=
  finProdFinEquiv (i,⟨0,s.pitch_pos⟩)

theorem retainedTime_val (i : Fin (s.parentClock k)) :
    (s.retainedTime i).val = i.val * s.pitch := by
  change 0 + s.pitch * i.val = _
  rw [zero_add,mul_comm]

variable [NeZero s.child] [NeZero s.parent] [NeZero (s.parentClock k)] [NeZero s.pitch]
    (e : 2 ∣ s.parent) (hk : 0 < k) (Ω : GroupQ)

theorem pin_plane (A : Circle.Data s.child (s.childClock k)) (i : Fin (s.parentClock k)) :
    Circle.plane s.pos (readCircle (s.geometry e hk) Ω A) i =
      Linear.block s.division (Circle.plane s.child_pos A (s.retainedTime i)) :=
  plane_block (s.geometry e hk) s.division (fun _ => rfl) (fun _ => rfl)
    (straight_axis (s.clock_pos hk) (s.clock_even k) s.large rfl)
    s.ratio s.child_pos s.pos Ω A i (s.retainedTime i) (s.retainedTime_val i)

theorem pin_sections {L : ℕ} (r : Plan s.parent L)
    (A : Circle.Data s.child (s.childClock k)) (i : Fin (s.parentClock k)) :
    Linear.B r (Weak.Coordinates.spatial s.pos (Circle.sections s.pos (finRotate (s.parentClock k))
      (seamAction Ω) (readCircle (s.geometry e hk) Ω A)).2 i) =
    Linear.B r (Linear.block s.division (Weak.Coordinates.spatial s.child_pos
      (Circle.sections s.child_pos (finRotate (s.childClock k)) (seamAction Ω) A).2
        (s.retainedTime i))) :=
  Circle.B_sections _ _ _ _ _ _ _ _ _ _ _ _ (s.pin_plane e hk Ω A i)

theorem pin_quotient {L : ℕ} (r : Plan s.parent L)
    {K : Type} [Fintype K] (label : K ≃ Aligned.FreeSlots (s.geometry e hk))
    (clock : ∀ j : ℤ, (s.geometry e hk).time.axis.t j = j*s.pitch)
    (z : Circle.Angles s.child_pos (s.childClock k)) (i : Fin (s.parentClock k)) :
    Linear.B r (Weak.Coordinates.spatial s.pos
      ((s.geometry_aligned e hk).quotient Ω label clock z).1 i) =
    Linear.B (.step s.division r) (Weak.Coordinates.spatial s.child_pos z (s.retainedTime i)) := by
  have v := s.pin_sections e hk Ω r (Circle.representative s.child_pos z) i
  rw [Circle.representative_sections] at v
  exact (congrArg (fun y => Linear.B r (Weak.Coordinates.spatial s.pos y i))
    ((s.geometry_aligned e hk).quotient_first Ω label clock z)).trans v

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep
