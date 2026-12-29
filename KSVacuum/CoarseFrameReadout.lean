import KSVacuum.CoarseDomination
import KSVacuum.RectMarginRound

/-!
# Reindexing the coarse spatial and temporal links by their two band readouts
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open MeasureTheory Bands Bands.Geometry

variable {κ I : Type}

abbrev Unused (p q : κ → I) := {e : I // e ∉ Set.range (Sum.elim p q)}

variable {p q : κ → I} (h : Function.Injective (Sum.elim p q))

def slots (h : Function.Injective (Sum.elim p q)) : Slots κ (Unused p q) ≃ I :=
  ((Equiv.ofInjective _ h).sumCongr (Equiv.refl (Unused p q))).trans
    (Equiv.sumCompl (fun e => e ∈ Set.range (Sum.elim p q)))

def decode (h : Function.Injective (Sum.elim p q)) (z : Chart κ (Unused p q)) : I → GroupQ :=
  assemble z ∘ (slots h).symm

theorem decode_left (z : Chart κ (Unused p q)) (i : κ) : decode h z (p i) = z.1.1 i := by
  change assemble z ((slots h).symm (slots h (aSlot i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem decode_right (z : Chart κ (Unused p q)) (i : κ) : decode h z (q i) = z.1.2 i := by
  change assemble z ((slots h).symm (slots h (bSlot i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem decode_free (z : Chart κ (Unused p q)) (i : Unused p q) :
    decode h z i.val = z.2 i := by
  change assemble z ((slots h).symm (slots h (rest i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

variable [Fintype κ] [Fintype I]

omit [Fintype κ] in
theorem unused_count [Fintype (Unused p q)] :
    Fintype.card (Unused p q) ≤ Fintype.card I :=
  Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun e => e ∉ Set.range (Sum.elim p q)))

theorem decode_law [Fintype (Unused p q)] : MeasurePreserving (decode h) (chartLaw κ (Unused p q)) (product probability I) := by
  have d := (measurePreserving_piCongrLeft (fun _ => probability) (slots h).symm).symm
    (MeasurableEquiv.piCongrLeft (fun _ => GroupQ) (slots h).symm)
  exact d.comp (assemble_law _ _)

end KSVacuum.Haar.Forest.Rect.CoarseFrame
