import KSVacuum.RegularUpperPressureQuadrature

/-!
# One finite quadrature sequence for all strip products
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Matrix
namespace MicroSlice
variable {Ω : Type} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable {M : ℕ} [NeZero M]

variable [CompactSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def planeApprox (Ω : Type) [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [CompactSpace Ω] : ℕ → SimpleFunc Ω Ω :=
  (stronglyMeasurable_id (α := Ω)).approx

theorem planeApprox_tendsto (x : Ω) :
    Tendsto (fun n => planeApprox Ω n x) atTop (𝓝 x) :=
  (stronglyMeasurable_id (α := Ω)).tendsto_approx x

theorem trace_tendsto {F : ZMod M → Ω → Ω → ℝ}
    (h : ∀ i, Continuous (Function.uncurry (F i))) :
    Tendsto (fun n => cycleTrace (fun i => atomMatrix μ (planeApprox Ω n) (F i)))
      atTop (𝓝 (cycle μ M F)) := by
  have q := word_continuous h
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn q.continuousOn
  simp_rw [atom_cycle,cycle]
  refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_
    (integrable_const _) ?_ ?_
  · intro n
    have r : Measurable (fun x : ZMod M → Ω => fun i => planeApprox Ω n (x i)) :=
      measurable_pi_iff.mpr fun i =>
        (planeApprox Ω n).measurable.comp (measurable_pi_apply i)
    exact (q.measurable.comp r).aestronglyMeasurable
  · exact fun _ => Eventually.of_forall fun _ => b _ (Set.mem_univ _)
  · exact Eventually.of_forall fun x => (q.tendsto x).comp
      (tendsto_pi_nhds.mpr fun i => planeApprox_tendsto (x i))

theorem power_tendsto (M : ℕ) [NeZero M] {K : Ω → Ω → ℝ} (h : Kernel K) :
    Tendsto (fun n => ((atomMatrix μ (planeApprox Ω n) K)^M).trace)
      atTop (𝓝 (cycle μ M (fun _ => K))) := by
  simpa only [trace_constant] using trace_tendsto μ (F := fun _ : ZMod M => K)
    (fun _ => h.continuous)

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
