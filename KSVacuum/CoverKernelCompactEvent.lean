import KSVacuum.CoverKernelCompactClock
import KSVacuum.RegularUpperCompactHistory

/-!
# The strict history event on the measured two-endpoint sample space
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace GridLevel

theorem transfer {X Y : ℕ} [NeZero X] [NeZero Y] {c B β : ℝ}
    {U : GridLevel X Y c B β}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : U.Links → ℝ≥0∞} {e : Ω ≃ᵐ U.Links}
    (q : MeasurePreserving e μ (U.haar.withDensity φ)) (D : Set U.Links) :
    μ.real (e ⁻¹' D) = μ.real Set.univ * (U.law φ).real D := by
  have k : U.partition φ = μ Set.univ := by
    have e : μ (e ⁻¹' Set.univ) = (U.haar.withDensity φ) Set.univ :=
      q.measure_preimage_equiv Set.univ
    rw [Set.preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at e
    exact e.symm
  have r : μ (e ⁻¹' D) = (U.haar.withDensity φ) D :=
    q.measure_preimage_equiv D
  change (μ (e ⁻¹' D)).toReal = (μ Set.univ).toReal * _
  rw [Measure.real,GridLevel.law,_root_.smul_apply,smul_eq_mul,k,← r]
  by_cases b : μ Set.univ = 0
  · have v : μ (e ⁻¹' D) = 0 :=
      ((measure_mono (Set.subset_univ _)).trans_eq b).antisymm bot_le
    simp [v,b]
  rw [ENNReal.toReal_mul,← mul_assoc,← ENNReal.toReal_mul,
    ENNReal.mul_inv_cancel b (measure_ne_top _ _),ENNReal.toReal_one,one_mul]

end GridLevel

open Physical Slices RunPlan MicroSlice.Tile
namespace FixedStop.Clock

variable {m N k r : ℕ} {x c t x₀ X y : ℝ} {a : FixedStop m N x y}
  (s : a.Clock k c t) [NeZero N] (h : Zone x₀ c y) (l₀ : x₀ ≤ x) (l₁ : x ≤ X)
  (p : 2 ≤ r) (u' : r ≤ 4) {B β : ℝ}
  (sf : scale c ≤ B) (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
local notation "P₀" => s.plan (lt_of_lt_of_le (by decide : 0 < 2) p)
local notation "T₀" => RunPlan.run P₀ h.time sf r₀ small
local notation "z₀" => spacing m (firstPitch m N) (x/N)
local notation "e₀" => s.record h p sf r₀ small

variable {R : ℕ} {τ D α A ρ H L : ℝ}
  (ready : RectPlan.Ready m R a.m_pos B β τ D α A ρ c H L
    y (floorLength x₀ c) (ceilLength X c))
  (ha : 0 < α) (gap : 200 ≤ R) (hρ : 0 < ρ)
  (hN : 2 ≤ N) (hm : 1 < m)
local notation "L₀" => Projection.fineLaw hN hm (h.start.trans_le l₀) (le_refl 0)
  (Slices.micro_pos (N := N) h.time) r s.inside
local notation "κ₀" => manyRate (standardWindows m a.m_pos) R ρ c B / 2 / 2

def historyEvent (ρ : ℝ) := (e₀) ⁻¹' (T₀).passes z₀ ρ (a.j+1) le_rfl

theorem historyEvent_measurable (ρ : ℝ) :
    MeasurableSet (s.historyEvent h p sf r₀ small ρ) :=
  (e₀).measurable ((T₀).passes_measurable _ _ _)

include l₀ l₁ u' ready ha gap hρ in
theorem removed (walk : 36*(x/N*c) ≤ 1) :
    (L₀).real (s.historyEvent h p sf r₀ small ρ)ᶜ ≤
      (L₀).real Set.univ * (faceLossPrice κ₀ * ceilLength X c ^ 3 * y) := by
  let : IsFiniteMeasure (L₀) := Projection.fine_finite hN hm (h.start.trans_le l₀) le_rfl
    (Slices.micro_pos (N := N) h.time) p s.inside
  rw [historyEvent,← Set.preimage_compl,
    GridLevel.transfer (s.measured h l₀ p sf r₀ small hN hm walk)]
  exact mul_le_mul_of_nonneg_left (s.history h l₀ l₁ p u' sf r₀ small ready ha gap hρ).2
    measureReal_nonneg

end FixedStop.Clock

end KSVacuum.Haar.Forest.Rect.Mesh
