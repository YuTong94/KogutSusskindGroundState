import KSVacuum.MinimumPathSections

/-!
# Integration preserves bounds for every spatial derivative on an open set
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.MinimumPath

open Set ContinuousMultilinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {F : E → ℝ → ℝ} {C : ℕ → ℝ} {x : E} {t : ℝ} {r : ℕ}
  (o : IsOpen S) (a : x ∈ S) (b : t ∈ Set.Ioo (0:ℝ) 1)
  (u : ∀ y ∈ S, ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ n : ℕ, ContDiffAt ℝ n F.uncurry (y,s))
  (v : ∀ y ∈ S, ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ n : ℕ, ‖iteratedFDeriv ℝ n (fun z => F z s) y‖ ≤ C n)

def meanPath (F : E → ℝ → ℝ) (x : E) := ∫ t in (0:ℝ)..1, F x t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem meanPath_eq :
    meanPath F = fun x => ∫ t in Set.Ioo (0:ℝ) 1, F x t := by
  ext x
  rw [meanPath,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

include o u v

theorem mean_series (r : ℕ) :
    HasFTaylorSeriesUpToOn r (meanPath F)
      (fun x i => ∫ t in Set.Ioo (0:ℝ) 1, series S F x t i) S := by
  rw [meanPath_eq]
  apply hasFTaylorSeriesUpToOn_integral_of_le_bound (F := F) (p := series S F)
    (bound := fun i _ => C i) o
  · intro y hy i _
    exact (section_cont o hy u i).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    intro y hy i _
    rw [section_eq o hy hs u]
    exact v y hy s hs i
  · intro i _
    exact integrableOn_const measure_Ioo_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact section_series o ht u r

include a

theorem mean_smooth (r : ℕ) : ContDiffAt ℝ r (meanPath F) x := by
  have e := mean_series o u v r
  have d : ContDiffOn ℝ r (meanPath F) S := e.contDiffOn (n := r)
  exact d.contDiffAt (o.mem_nhds a)

theorem mean_entry (r : ℕ) : iteratedFDeriv ℝ r (meanPath F) x =
    ∫ t in Set.Ioo (0:ℝ) 1, iteratedFDeriv ℝ r (fun z => F z t) x := by
  have e := (mean_series o u v r).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := r) le_rfl o.uniqueDiffOn a
  rw [iteratedFDerivWithin_of_isOpen _ o a] at e
  rw [← e]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ h => section_eq o a h u r

theorem mean_bound (r : ℕ) : ‖iteratedFDeriv ℝ r (meanPath F) x‖ ≤ C r := by
  rw [mean_entry o a u v]
  have e := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun t => iteratedFDeriv ℝ r (fun z => F z t) x)
    measure_Ioo_lt_top (fun t ht => v x a t ht r)
  simpa [Real.volume_real_Ioo] using e

end KSVacuum.MinimumPath
