import KSVacuum.CircleSplit
import KSVacuum.AngleSlots
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The tree quotient in the terminal angular coordinates
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Circle

open Haar
open Weak
variable {N T : ℕ} (hn : 0 < N) (σ : Fin T → Fin T) (O : Twist T)

abbrev Parameters (N T : ℕ) := GaugeIndex N T → ℝ
abbrev Angles (hn : 0 < N) (T : ℕ) := Coordinates.Space hn (Fin T)
abbrev AngularSlot (hn : 0 < N) (T : ℕ) := Fin T × Coordinates.Slot hn × Fin 3

/-- A non-reserved slot is either a spatial nontree link or a time
link at a vertex different from the spatial root. -/
def angularIndex (T : ℕ) : QuotientSlot hn T ≃ AngularSlot hn T where
  toFun
    | ⟨⟨t,.inl e,a⟩,h⟩ => (t,.inl ⟨e,h⟩,a)
    | ⟨⟨t,.inr v,a⟩,h⟩ => (t,.inr ⟨v,h⟩,a)
  invFun
    | ⟨t,.inl e,a⟩ => ⟨⟨t,.inl e.val,a⟩,e.property⟩
    | ⟨t,.inr v,a⟩ => ⟨⟨t,.inr v.val,a⟩,v.property⟩
  left_inv := by rintro ⟨⟨t,e|v,a⟩,h⟩ <;> rfl
  right_inv := by rintro ⟨t,e|v,a⟩ <;> rfl

private def euclidean (I : Type) [Fintype I] :
    (I → ℝ) ≃ᵐ EuclideanSpace ℝ I where
  toFun := WithLp.toLp 2
  invFun := WithLp.ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (PiLp.volume_preserving_toLp I).measurable
  measurable_invFun := (PiLp.volume_preserving_ofLp I).measurable

def toAngles (T : ℕ) : (QuotientSlot hn T → ℝ) ≃ᵐ Angles hn T :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (angularIndex hn T)).trans
    (euclidean (AngularSlot hn T))

theorem angles_law (T : ℕ) : MeasurePreserving (toAngles hn T) volume volume :=
  (PiLp.volume_preserving_toLp (AngularSlot hn T)).comp
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (angularIndex hn T))

theorem angles_symm (z : Angles hn T) (i : QuotientSlot hn T) :
    (toAngles hn T).symm z i = z (angularIndex hn T i) := by
  let f := (toAngles hn T).symm z
  have h := MeasurableEquiv.piCongrLeft_apply_apply (angularIndex hn T) (β := fun _ => ℝ) f i
  change toAngles hn T f (angularIndex hn T i) = f i at h
  rw [show toAngles hn T f = z from (toAngles hn T).apply_symm_apply z] at h
  exact h.symm

def sections : Data N T ≃ᵐ Parameters N T × Angles hn T :=
  (split hn σ O).trans ((MeasurableEquiv.refl _).prodCongr (toAngles hn T))

theorem sections_law :
    MeasurePreserving (sections hn σ O) volume (volume.prod volume) :=
  ((MeasurePreserving.id volume).prod (angles_law hn T)).comp (split_law hn σ O)

end KSVacuum.QuotientVolume.Circle
