import KSVacuum.MinimumPathCompact

/-!
# The stationary-value interpolation formula by comparing the two minima
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.MinimumPath

variable {E : Type} [TopologicalSpace E] {S : Set E} {x : ℝ → E}
  {A B : E → ℝ} {t : ℝ}
open Set

namespace Path
variable (h : Path S A B x)
include h

theorem slopes (ht : t ∈ Icc (0:ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (l : t < u) :
    B (x u) ≤ slope (value A B x) t u ∧ slope (value A B x) t u ≤ B (x t) := by
  have i := h.least t ht _ (h.mem u hu)
  have j := h.least u hu _ (h.mem t ht)
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr l),div_le_iff₀ (sub_pos.mpr l)]
  unfold value at *
  constructor <;> linarith

theorem continuous_slope : ContinuousOn (fun s => B (x s)) (Icc (0:ℝ) 1) :=
  h.perturbation.comp h.continuous h.mem

theorem right (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (value A B x) (B (x t)) (Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have v := Icc_mem_nhds ht.1 ht.2
  have w := h.continuous_slope.continuousAt v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (w.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds v,self_mem_nhdsWithin] with u hu l
    exact (h.slopes (Ioo_subset_Icc_self ht) hu l).1
  filter_upwards [mem_nhdsWithin_of_mem_nhds v,self_mem_nhdsWithin] with u hu l
  exact (h.slopes (Ioo_subset_Icc_self ht) hu l).2

theorem formula :
    value A B x 1 = A (x 0) + ∫ s in (0:ℝ)..1, B (x s) := by
  have d : IntervalIntegrable (fun s => B (x s)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]; exact h.continuous_slope)
  have t := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    h.continuous_value (fun _ hu => h.right hu) d
  rw [t]
  simp only [value,zero_mul,add_zero]
  ring

end Path

end KSVacuum.MinimumPath
