import KSVacuum.WeakQuotientPassage
import KSVacuum.WeakQuotientBlocks

/-!
# The actual-quotient Jacobian from a covariant forest and star chart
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

variable {hn hm σ O τ R b k}
namespace Compatible

variable (h : Compatible hn hm σ O τ R b k)

def split : Angles hn T ≃ᵐ Angles hm S × Z := h.triangular.split

theorem split_apply (z : Angles hn T) :
    h.split z =
      ((sections hm τ R (b (representative hn z)).2.1).2,(b (representative hn z)).2.2) := by
  change (passage hn hm σ O τ R b (0,z)).2 = _
  rw [passage_apply,shift_zero,add_zero]

theorem law [SFinite (volume : Measure Z)] {c : ℝ≥0∞}
    (g : MeasurePreserving k volume (volume.prod volume))
    (e : MeasurePreserving b volume (c • volume.prod (volume.prod volume))) :
    MeasurePreserving h.split volume (c • volume.prod volume) := by
  let : Measure.IsAddRightInvariant (volume : Measure ((H → ℝ) × Parameters M S)) :=
    inferInstanceAs (Measure.IsAddRightInvariant
      ((volume : Measure (H → ℝ)).prod (volume : Measure (Parameters M S))))
  exact h.triangular.law g (passage_law hn hm σ O τ R b e)

/-- Once the internal and retained gauge parameters have been separated
by a unit-Jacobian chart, the entire quotient Jacobian is supplied by the
six-link matrices alone. -/
theorem star_law [SFinite (volume : Measure Z)] {I J : Type} [Fintype I] [Fintype J]
    {u : Block.Data I J (H → ℝ) (Data N T) (Data M S) Z}
    {n : ℕ} {p : 0 < n} (r : Compatible hn hm σ O τ R (u.block n p) k)
    (g : MeasurePreserving k volume (volume.prod volume)) :
    MeasurePreserving r.split volume
      (ENNReal.ofReal ((n:ℝ)^(24*Fintype.card I)) • volume.prod volume) :=
  r.law g (u.block_law n p)

end Compatible

end KSVacuum.QuotientVolume.Circle
