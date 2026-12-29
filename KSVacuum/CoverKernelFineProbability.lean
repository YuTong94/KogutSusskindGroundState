import KSVacuum.CoverKernelFineRecord
import KSVacuum.RegularUpperFaces

/-!
# Tail probabilities transfer through the exact microscopic identification
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal
variable {N l m n j i : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
namespace ScheduledRun
variable (a : ScheduledRun g l n j) [NeZero N] {B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
local notation "t₀" => (a.plan.run hc sf r₀ small)
local notation "s₀" => (spacing m n (x/N))
local notation "P₀" => Sigma.snd (Plan.manuscript m hm N)
variable (d : Size N) (hx : 0 < x) (hδ : 0 < c*g.b/x)
  {φ : ((a.plan.run hc sf r₀ small).level 0).Links → ℝ≥0∞}
  (q : MeasurePreserving a.source (Microscopic.measure d g hx hδ l)
    (((a.plan.run hc sf r₀ small).level 0).haar.withDensity φ))

include q

theorem normalized (h : 2 ≤ l) (D : Set ((a.plan.run hc sf r₀ small).level 0).Links) :
    (Microscopic.measure d g hx hδ l).real (a.source ⁻¹' D) =
      (Microscopic.measure d g hx hδ l).real Set.univ *
        (((a.plan.run hc sf r₀ small).level 0).law φ).real D := by
  let μ := Microscopic.measure d g hx hδ l
  let : IsFiniteMeasure μ := Microscopic.finite d g hx hδ h
  have k : ((a.plan.run hc sf r₀ small).level 0).partition φ = μ Set.univ := by
    have e : μ (a.source ⁻¹' Set.univ) = (((t₀).level 0).haar.withDensity φ) Set.univ :=
      q.measure_preimage_equiv Set.univ
    rw [Set.preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at e
    exact e.symm
  have r : μ (a.source ⁻¹' D) = (((a.plan.run hc sf r₀ small).level 0).haar.withDensity φ) D :=
    q.measure_preimage_equiv D
  change (μ (a.source ⁻¹' D)).toReal = (μ Set.univ).toReal * _
  rw [Measure.real,GridLevel.law,_root_.smul_apply,smul_eq_mul,k,← r]
  by_cases b : μ Set.univ = 0
  · have v : μ (a.source ⁻¹' D) = 0 :=
      ((measure_mono (Set.subset_univ _)).trans_eq b).antisymm bot_le
    simp [v,b]
  rw [ENNReal.toReal_mul,← mul_assoc,← ENNReal.toReal_mul,
    ENNReal.mul_inv_cancel b (measure_ne_top _ _),ENNReal.toReal_one,one_mul]

theorem transfer (h : 2 ≤ l) {D : Set ((a.plan.run hc sf r₀ small).level 0).Links} {u : ℝ}
    (b : (((a.plan.run hc sf r₀ small).level 0).law φ).real D ≤ u)
    {E : Set (Microscopic.SampleSpace g l)} (v : E ⊆ a.source ⁻¹' D) :
    (Microscopic.measure d g hx hδ l).real E ≤
      (Microscopic.measure d g hx hδ l).real Set.univ * u := by
  let : IsFiniteMeasure (Microscopic.measure d g hx hδ l) := Microscopic.finite d g hx hδ h
  refine (measureReal_mono v).trans ?_
  rw [a.normalized hc sf r₀ small d hx hδ q h D]
  exact mul_le_mul_of_nonneg_left b measureReal_nonneg

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
