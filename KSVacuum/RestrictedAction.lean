import KSVacuum.HaarBox

/-!
# An effective action on a restricted product of link variables

The action includes any finite-volume remainder. The two bounds
are needed on different sets. A lower bound for the action suffices
on the whole regular domain, and the upper bound is local.
-/

noncomputable section
open MeasureTheory Real Set
namespace KSVacuum.Haar

variable {ι : Type} [Fintype ι] {E ρ : ℝ}

structure RestrictedAction (ι : Type) [Fintype ι] (ρ E : ℝ) where
  good : Set (ι → GroupQ)
  measurable : MeasurableSet good
  includes : box ι ρ ⊆ good
  action : (ι → GroupQ) → ℝ
  borel : Measurable action
  floor : ∀ y ∈ good, -E ≤ action y
  ceiling : ∀ y ∈ box ι ρ, action y ≤ E

namespace RestrictedAction
variable (a : RestrictedAction ι ρ E)

def density := a.good.indicator fun y => exp (-a.action y)

def law (C : ℝ) := (product probability ι).withDensity
  (a.good.indicator fun y => ENNReal.ofReal (exp (C-a.action y)))

theorem law_eq (C : ℝ) : a.law C = (product probability ι).withDensity
    (fun y => ENNReal.ofReal (exp C * a.density y)) := by
  unfold law
  congr 1
  funext y
  by_cases h : y ∈ a.good
  · rw [density,indicator_of_mem h,indicator_of_mem h,sub_eq_add_neg,exp_add]
  rw [density,indicator_of_notMem h,indicator_of_notMem h,mul_zero,ENNReal.ofReal_zero]

theorem meas : Measurable a.density := (a.borel.neg.exp).indicator a.measurable

theorem bounds (y : ι → GroupQ) : a.density y ∈ Icc (0:ℝ) (exp E) := by
  by_cases h : y ∈ a.good
  · rw [density,indicator_of_mem h]
    exact ⟨(exp_pos _).le,exp_le_exp.mpr (neg_le.mp (a.floor y h))⟩
  rw [density,indicator_of_notMem h]
  exact ⟨le_rfl,(exp_pos _).le⟩

theorem local_lower {y : ι → GroupQ} (h : y ∈ box ι ρ) : exp (-E) ≤ a.density y := by
  rw [density,indicator_of_mem (a.includes h)]
  exact exp_le_exp.mpr (neg_le_neg (a.ceiling y h))

theorem int : Integrable a.density (product probability ι) := by
  exact (integrable_const (exp E)).mono' a.meas.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [norm_of_nonneg (a.bounds y).1]; exact (a.bounds y).2)

theorem total (C : ℝ) : (a.law C).real univ =
    exp C * ∫ y, a.density y ∂product probability ι := by
  rw [a.law_eq,Measure.real,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal (a.int.const_mul (exp C))
      (ae_of_all _ fun y => mul_nonneg (exp_pos _).le (a.bounds y).1),
    ENNReal.toReal_ofReal (integral_nonneg fun y =>
      mul_nonneg (exp_pos _).le (a.bounds y).1),integral_const_mul]

end RestrictedAction
end KSVacuum.Haar
