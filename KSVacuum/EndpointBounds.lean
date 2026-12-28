import KSVacuum.ShiftedPlanes

/-!
# Slab estimates for a test on the whole circle

The hypothesis on the rejected mass is unshifted and has no rows or
conditional densities in it. The factor two can be absorbed by reducing
the second stopping scale.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Physical
open Haar Transfer Bands TimeRing

variable {N m n k : ℕ} {x x₀ X δ t A : ℝ} {hm : 1 < m} {w : Costs}

namespace Problem
variable (p : Problem N m) (ht : 0 < t)

variable {T : Type} [MeasurableSpace T] {ν : Measure T}
    (e : Endpoints (p.edgeLaw (div_pos ht p.hx)) ν)
local notation "Q" => p.spectrum.Q (2*t/p.x)
local notation "Z" => p.spectrum.Z (2*t/p.x)
local notation "R" => Retained.rows (p.kept ht e.retain)

theorem edge_total : (p.edgeLaw (div_pos ht p.hx)).real univ = Z := by
  rw [p.edge_apply _ MeasurableSet.univ,setIntegral_univ,
    mul_div_assoc,← p.raw_total (div_pos ht p.hx),Rows.total]
  rfl

include e in
theorem endpoint_total : ν.real univ = Z := by
  have a := e.first.measureReal_preimage MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ,p.edge_total ht] at a
  exact a

include e in
theorem endpoint_positive : 0 < ν.real univ := by
  rw [p.endpoint_total ht e]
  exact p.spectrum.Z_pos (div_pos (mul_pos (by norm_num) ht) p.hx)

theorem endpoint_source {A : Set (Config N)} (hA : MeasurableSet A) :
    (R).marginal A / Q ≤ ν.real (e.left ⁻¹' A ∩ e.regular) / ν.real univ ∧
    (R).marginal A / Q ≤ ν.real (e.right ⁻¹' A ∩ e.regular) / ν.real univ := by
  rw [p.edge_normalized,← p.endpoint_total ht e]
  have h := (p.endpoint_positive ht e).le
  exact ⟨div_le_div_of_nonneg_right (e.under hA).1 h,
    div_le_div_of_nonneg_right (e.under hA).2 h⟩

theorem endpoint_loss [IsFiniteMeasure ν] {a : ℝ} (ha : 2 * ν.real e.regularᶜ ≤ ν.real univ * a) :
    (R).failureMass ≤ Q * a := by
  have b := p.spectrum.Q_ge_one (div_pos (mul_pos (by norm_num : (0:ℝ) < 2) ht) p.hx)
  apply (R).failure_probability (zero_lt_one.trans_le b) (p.kept ht e.retain).full
  rw [p.edge_normalized,← p.endpoint_total ht e,setIntegral_univ,
    le_div_iff₀ (p.endpoint_positive ht e)]
  exact le_trans (by linarith) e.lower

theorem endpoint_target
    (h : MeasurePreserving (fun z => (e.left z,e.right z)) ν
      (p.pairLaw (div_pos ht p.hx))) {A B : Set (Config N)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (R).joint A B / Q = ν.real ((fun z => (e.left z,e.right z)) ⁻¹' (A ×ˢ B)) / ν.real univ := by
  rw [p.pair_normalized, h.measureReal_preimage (hA.prod hB).nullMeasurableSet,
    p.endpoint_total ht e]

end Problem
end KSVacuum.Physical
