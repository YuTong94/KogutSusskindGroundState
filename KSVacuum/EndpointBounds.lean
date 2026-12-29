import KSVacuum.ShiftedPlanes

/-!
# Slab estimates for a test on the whole circle

The two endpoint fractions are tested separately. Each one loses only
the probability of the discarded event in the underlying history law.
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
local notation "R" => Retained.rows (p.kept ht (e.rootFraction e.left))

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

theorem endpoint_source {f : T → Config N}
    (hf : MeasurePreserving f ν (p.edgeLaw (div_pos ht p.hx)))
    {A : Set (Config N)} (hA : MeasurableSet A) :
    (p.kept ht (e.rootFraction f)).rows.marginal A / Q =
      ν.real (f ⁻¹' A ∩ e.regular) / ν.real univ := by
  rw [p.edge_normalized,e.root_mass hf hA,p.endpoint_total ht e]

theorem endpoint_loss [IsFiniteMeasure ν] {f : T → Config N}
    (hf : MeasurePreserving f ν (p.edgeLaw (div_pos ht p.hx)))
    {a : ℝ} (ha : ν.real e.regularᶜ ≤ ν.real univ * a) :
    (p.kept ht (e.rootFraction f)).rows.failureMass ≤ Q * a := by
  have b := p.spectrum.Q_ge_one (div_pos (mul_pos (by norm_num : (0:ℝ) < 2) ht) p.hx)
  apply Rows.failure_probability _ (zero_lt_one.trans_le b) (p.kept ht (e.rootFraction f)).full
  rw [p.endpoint_source ht e hf MeasurableSet.univ,preimage_univ,univ_inter,
    le_div_iff₀ (p.endpoint_positive ht e)]
  linarith only [ha,measureReal_add_measureReal_compl (μ := ν) e.meas]

theorem endpoint_target
    (h : MeasurePreserving (fun z => (e.left z,e.right z)) ν
      (p.pairLaw (div_pos ht p.hx))) {A B : Set (Config N)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (R).joint A B / Q = ν.real ((fun z => (e.left z,e.right z)) ⁻¹' (A ×ˢ B)) / ν.real univ := by
  rw [p.pair_normalized, h.measureReal_preimage (hA.prod hB).nullMeasurableSet,
    p.endpoint_total ht e]

end Problem
end KSVacuum.Physical
