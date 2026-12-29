import KSVacuum.RegularUpperHolderBorel
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Bounded continuous approximation of a two-plane mark
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice
variable {Ω : Type} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  {F : Ω → Ω → ℝ} {m : ℕ} [NeZero m]

open scoped ENNReal

structure Approximation (F : Ω → Ω → ℝ) (G : ℕ → Ω → Ω → ℝ) : Prop where
  continuous : ∀ n, Continuous (Function.uncurry (G n))
  bound : ∃ C : ℝ, ∀ n x y, ‖G n x y‖ ≤ C
  limit : ∀ᵐ p ∂μ.prod μ, Tendsto (fun n => G n p.1 p.2) atTop (𝓝 (F p.1 p.2))

theorem Mark.approximate (h : Mark F) : ∃ G, Approximation μ F G := by
  obtain ⟨C,c⟩ := h.bounded
  have b (p : Ω × Ω) : |Function.uncurry F p| ≤ |C| := by
    rw [abs_of_nonneg (show 0 ≤ Function.uncurry F p from h.nonneg _ _)]
    exact (c p.1 p.2).trans (le_abs_self _)
  have i : Integrable (Function.uncurry F) (μ.prod μ) :=
    (integrable_const |C|).mono' h.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (b x))
  let ε (n : ℕ) := ENNReal.ofReal (1 / ((n:ℝ)+1))
  have r : Tendsto ε atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose g d _ using fun n => (memLp_one_iff_integrable.mpr i).exists_boundedContinuous_eLpNorm_sub_le
    ENNReal.one_ne_top (show ε n ≠ 0 by unfold ε; positivity)
  have t : TendstoInMeasure (μ.prod μ) (fun n => ⇑(g n)) atTop (Function.uncurry F) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero (α := ℝ≥0∞))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r
      (fun _ => bot_le) ?_
    intro n
    exact (eLpNorm_sub_comm (⇑(g n)) (Function.uncurry F) 1 (μ.prod μ)).trans_le (d n)
  obtain ⟨φ,_,l⟩ := t.exists_seq_tendsto_ae
  refine ⟨fun n x y => max 0 (min |C| (g (φ n) (x,y))),⟨?_,⟨|C|,?_⟩,?_⟩⟩
  · intro n
    exact continuous_const.max (continuous_const.min (g (φ n)).continuous)
  · intro n x y
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (min_le_left _ _)
  · filter_upwards [l] with p e
    have w := tendsto_const_nhds (x := (0:ℝ)) |>.max
      ((tendsto_const_nhds (x := |C|)).min e)
    rw [min_eq_right ((le_abs_self _).trans (b p)),
      max_eq_right (show 0 ≤ Function.uncurry F p from h.nonneg _ _)] at w
    exact w

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
