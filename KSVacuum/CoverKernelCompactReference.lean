import KSVacuum.PhysicalReference
import KSVacuum.CoverKernelCompactPartition

/-!
# Endpoint comparisons directly from a measured event and a scalar mass bound

The ordinary comparison uses the same projection as the strict comparison.
No terminal density representation is needed at the second stop.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Physical
open Haar Transfer Bands TimeRing

variable {N m n k : ℕ} {x x₀ X δ t A : ℝ} {hm : 1 < m} {w : Costs}

namespace Microscopic

variable {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
    {μ : Measure Ω} {ν : Measure T} {C E B : ℝ} {e : Endpoints μ ν}

structure GeneralReference (e : Endpoints μ ν) (w : Costs) where
  hierarchy : Tower w Ω
  C : ℝ
  E : ℝ
  F : ℝ
  upper : E+F ≤ w.U
  lower : E+F ≤ w.V
  regular : Set T
  meas : MeasurableSet regular
  partition : ν.real univ ∈ Icc (exp (C-F)) (exp (C+F))
  strict : Change (hierarchy.X hierarchy.n).source (ν.restrict e.regular) C E
  ordinary : Change (hierarchy.X hierarchy.n).target (ν.restrict regular) C E
  readStrict : ∀ᵐ y ∂(hierarchy.X hierarchy.n).source,
    e.left (strict.decode y) = hierarchy.plane ((hierarchy.X hierarchy.n).left y) ∧
    e.right (strict.decode y) = hierarchy.plane ((hierarchy.X hierarchy.n).right y)
  readOrdinary : ∀ᵐ y ∂(hierarchy.X hierarchy.n).target,
    (e.left (ordinary.decode y),e.right (ordinary.decode y)) =
      ((hierarchy.X hierarchy.n).read hierarchy.meas).band y

namespace GeneralReference

variable (r : GeneralReference e w)
local notation "H" => GeneralReference.hierarchy r
local notation "Y" => Layout.X (Tower.toLayout H) (Layout.n (Tower.toLayout H))

include r in
theorem positive : 0 < ν.real univ :=
  (exp_pos _).trans_le r.partition.1

theorem source {A : Set Ω} (hA : MeasurableSet A) :
    ν.real (e.left ⁻¹' A ∩ e.regular) / ν.real univ ≤
      exp w.U * (Y).source.real (((H).plane ∘ (Y).left) ⁻¹' A) ∧
    ν.real (e.right ⁻¹' A ∩ e.regular) / ν.real univ ≤
      exp w.U * (Y).source.real (((H).plane ∘ (Y).right) ⁻¹' A) := by
  constructor
  · apply r.strict.source_mass r.positive r.partition.1 r.upper (e.first.measurable hA)
    filter_upwards [r.readStrict] with y h
    exact (congrArg (· ∈ A) h.1).to_iff
  apply r.strict.source_mass r.positive r.partition.1 r.upper (e.last.measurable hA)
  filter_upwards [r.readStrict] with y h
  exact (congrArg (· ∈ A) h.2).to_iff

variable [IsFiniteMeasure ν]

theorem target {A D : Set Ω} (hA : MeasurableSet A) (hD : MeasurableSet D) :
    exp (-w.V) * (Y).target.real (((Y).read (H).meas).band ⁻¹' (A ×ˢ D)) ≤
      ν.real ((fun z => (e.left z,e.right z)) ⁻¹' (A ×ˢ D)) / ν.real univ := by
  apply r.ordinary.target_mass r.positive r.partition.2 r.lower
    ((e.first.measurable.prodMk e.last.measurable) (hA.prod hD))
  filter_upwards [r.readOrdinary] with y h
  exact (congrArg (· ∈ A ×ˢ D) h).to_iff

end GeneralReference
end Microscopic
end KSVacuum.Physical
