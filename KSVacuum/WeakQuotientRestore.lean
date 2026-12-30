import KSVacuum.WeakQuotientJacobian
import KSVacuum.WeakQuotientInverse

/-!
# Lift the angular inverse to the forest-fixed full representative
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
variable (h : Adapted w hd τ R b read)

theorem split_sections (x : Data N (S*d)) :
    h.split (sections hn (advance hd τ) (rotate R d) x).2 =
      ((sections hm τ R (b.block d hd x).2.1).2,(b.block d hd x).2.2) := by
  obtain ⟨⟨p,z⟩,rfl⟩ :=
    (sections hn (advance hd τ) (rotate R d)).symm.surjective x
  rw [MeasurableEquiv.apply_symm_apply,sections_inverse,h.compatible
    (representative hn z) p]
  dsimp only
  rw [sections_add,split,h.compatible.split_apply]

theorem split_restore (y : Data M S) (z : Z) :
    h.split (sections hn (advance hd τ) (rotate R d) (b.restore d hd y z)).2 =
      ((sections hm τ R y).2,z) := by
  rw [h.split_sections,b.restore_block]

theorem lift (y : Angles hm S) (z : Z) :
    h.split.symm (y,z) =
      (sections hn (advance hd τ) (rotate R d)
        (b.restore d hd (representative hm y) z)).2 := by
  apply h.split.injective
  rw [MeasurableEquiv.apply_symm_apply,h.split_restore]
  have t := sections_shift hm τ R 0 y
  rw [shift_zero,add_zero] at t
  rw [t]

include h in
theorem restore_read (y : Data M S) (z : Z) :
    read (b.restore d hd y z) = y := by
  rw [← h.star,b.restore_block]

include h in
theorem U_zero (z : Z) : read (b.U d hd z) = 0 := h.restore_read 0 z

end Adapted

end KSVacuum.QuotientVolume.Interval.Anchors
