import KSVacuum.WeakQuotientRegroup
import KSVacuum.WeakQuotientSection

/-!
# Blocking a tree section before cancelling gauge coordinates
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Circle

open scoped ENNReal
variable {N M T S : ℕ} {H Z : Type} [Fintype H] [MeasureSpace Z]
    (hn : 0 < N) (hm : 0 < M)
    (σ : Fin T → Fin T) (O : Twist T) (τ : Fin S → Fin S) (R : Twist S)
    (b : Data N T ≃ᵐ (H → ℝ) × Data M S × Z)
    (k : Parameters N T ≃ᵐ (H → ℝ) × Parameters M S)

def passage :
    Parameters N T × Angles hn T ≃ᵐ
      ((H → ℝ) × Parameters M S) × Angles hm S × Z :=
  ((sections hn σ O).symm.trans b).trans
    (((MeasurableEquiv.refl _).prodCongr
      ((sections hm τ R).prodCongr (.refl _))).trans (regroup _ _ _ _))

theorem passage_apply (g : Parameters N T) (z : Angles hn T) :
    passage hn hm σ O τ R b (g,z) =
      let u := b (representative hn z + shift hn σ O g)
      let y := sections hm τ R u.2.1
      ((u.1,y.1),y.2,u.2.2) := by
  rw [← sections_inverse]
  rfl

theorem passage_law [SFinite (volume : Measure Z)] {c : ℝ≥0∞}
    (h : MeasurePreserving b volume (c • volume.prod (volume.prod volume))) :
    MeasurePreserving (passage hn hm σ O τ R b) (volume.prod volume)
      (c • (volume.prod volume)) := by
  have u := h.comp ((sections_law hn σ O).symm (sections hn σ O))
  have v := (MeasurePreserving.id (volume : Measure (H → ℝ))).prod
    ((sections_law hm τ R).prod (MeasurePreserving.id (volume : Measure Z)))
  exact ((regroup_law.comp v).smul_measure c).comp u

/-- This is the required covariance of the three full coordinate blocks
under redundant directions. -/
def Compatible : Prop :=
  ∀ x g, b (x + shift hn σ O g) =
    ((k g).1 + (b x).1,(b x).2.1 + shift hm τ R (k g).2,(b x).2.2)

variable {hn hm σ O τ R b k} (h : Compatible hn hm σ O τ R b k)

include h in
theorem Compatible.formula (g : Parameters N T) (z : Angles hn T) :
    passage hn hm σ O τ R b (g,z) =
      (k g + (passage hn hm σ O τ R b (0,z)).1,
       (passage hn hm σ O τ R b (0,z)).2) := by
  rw [passage_apply,passage_apply,shift_zero,add_zero,h]
  dsimp only
  rw [sections_add]
  rfl

def Compatible.triangular :
    Triangular (Parameters N T) ((H → ℝ) × Parameters M S)
      (Angles hn T) (Angles hm S × Z) where
  full := passage hn hm σ O τ R b
  gauge := k
  offset z := (passage hn hm σ O τ R b (0,z)).1
  measurable := ((passage hn hm σ O τ R b).measurable.comp
    (measurable_const.prodMk measurable_id)).fst
  base z := (passage hn hm σ O τ R b (0,z)).2
  compute := h.formula

end KSVacuum.QuotientVolume.Circle
