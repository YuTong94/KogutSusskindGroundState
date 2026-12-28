import KSVacuum.FirstStopping
import KSVacuum.CommonEndpoints
import KSVacuum.NormalizedChange
import KSVacuum.HaarCompletion
import KSVacuum.NeumannStep

/-!
# Reference laws at the second stopping scale

The second action, box and scalar may be completely different from
those at the first stopping scale. The scalar is shared by both
restrictions of the same history law.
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

theorem First.partition [IsFiniteMeasure ν] (d : First ν C E B) :
    ν.real univ ∈ Icc (exp (C-E-B)) (2*exp (C+E)) := by
  obtain ⟨W,⟨a,b⟩,h,z⟩ := d.mass
  exact ⟨a.trans h,by linarith⟩

structure Reference (e : Endpoints μ ν) (w : Costs) where
  hierarchy : Layout w Ω
  fill : Filling (hierarchy.X 0) w.D
  charts : ∀ i, i < hierarchy.n → Neumann.Evidence (hierarchy.X i) (hierarchy.X (i+1)) (hierarchy.l i)
  C : ℝ
  E : ℝ
  B : ℝ
  upper : 2*E+B ≤ w.U
  lower : 2*E+log 2 ≤ w.V
  terminal : First ν C E B
  strict : Change (hierarchy.X hierarchy.n).source (ν.restrict e.regular) C E
  ordinary : Change (hierarchy.X hierarchy.n).target (ν.restrict terminal.regular) C E
  readStrict : ∀ᵐ y ∂(hierarchy.X hierarchy.n).source,
    e.left (strict.decode y) = hierarchy.plane ((hierarchy.X hierarchy.n).left y) ∧
    e.right (strict.decode y) = hierarchy.plane ((hierarchy.X hierarchy.n).right y)
  readOrdinary : ∀ᵐ y ∂(hierarchy.X hierarchy.n).target,
    (e.left (ordinary.decode y),e.right (ordinary.decode y)) =
      ((hierarchy.X hierarchy.n).read hierarchy.meas).band y

namespace Reference

variable [IsFiniteMeasure ν] (r : Reference e w)
local notation "H" => Reference.hierarchy r
local notation "Y" => Layout.X H (Layout.n H)

def tower (r : Reference e w) : Tower w Ω where
  toLayout := r.hierarchy
  fill := r.fill.dominates
  matchBands i h := (r.charts i h).descent

include r in
theorem positive : 0 < ν.real univ :=
  (exp_pos _).trans_le r.terminal.partition.1

theorem source {A : Set Ω} (hA : MeasurableSet A) :
    ν.real (e.left ⁻¹' A ∩ e.regular) / ν.real univ ≤
      exp w.U * (Y).source.real (((H).plane ∘ (Y).left) ⁻¹' A) ∧
    ν.real (e.right ⁻¹' A ∩ e.regular) / ν.real univ ≤
      exp w.U * (Y).source.real (((H).plane ∘ (Y).right) ⁻¹' A) := by
  constructor
  · apply r.strict.source r.positive r.terminal.partition.1 r.upper (e.first.measurable hA)
    filter_upwards [r.readStrict] with y h
    exact (congrArg (· ∈ A) h.1).to_iff
  apply r.strict.source r.positive r.terminal.partition.1 r.upper (e.last.measurable hA)
  filter_upwards [r.readStrict] with y h
  exact (congrArg (· ∈ A) h.2).to_iff

theorem target {A D : Set Ω} (hA : MeasurableSet A) (hD : MeasurableSet D) :
    exp (-w.V) * (Y).target.real (((Y).read (H).meas).band ⁻¹' (A ×ˢ D)) ≤
      ν.real ((fun z => (e.left z,e.right z)) ⁻¹' (A ×ˢ D)) / ν.real univ := by
  apply r.ordinary.target r.positive r.terminal.partition.2 r.lower
    ((e.first.measurable.prodMk e.last.measurable) (hA.prod hD))
  filter_upwards [r.readOrdinary] with y h
  exact (congrArg (· ∈ A ×ˢ D) h).to_iff

end Reference
end Microscopic
end KSVacuum.Physical
