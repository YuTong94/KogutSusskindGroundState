import KSVacuum.MicroEulerComparison

/-!
# Strict separation of distinct continuous paths by the action comparison term
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {p v : RealPath N M}

theorem separation_nonneg (p v : RealPath N M) (t : ℝ) :
    0 ≤ separation p v t := mul_nonneg (by norm_num) (mass_nonneg _)

theorem separation_integral (p v : RealPath N M) :
    0 ≤ ∫ t in (0:ℝ)..1, separation p v t :=
  intervalIntegral.integral_nonneg zero_le_one fun t _ => separation_nonneg p v t

theorem separation_strict (h : (∫ t in (0:ℝ)..1, separation p v t) ≤ 0) : v = p := by
  have a := h.antisymm (separation_integral p v)
  have b : separation p v =ᵐ[volume.restrict (Set.Icc (0:ℝ) 1)] 0 := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (Eventually.of_forall (separation_nonneg p v))
      ((separation_cont p v).intervalIntegrable 0 1)).mp a
  have c := Measure.eqOn_Icc_of_ae_eq volume (zero_ne_one : (0:ℝ) ≠ 1) b (separation_cont p v).continuousOn
    continuous_const.continuousOn
  apply ContinuousMap.ext
  intro t
  have d : separation p v t = 0 := c t.2
  rw [separation,extend_val,extend_val] at d
  have e : mass (v t - p t) = 0 := by linarith only [d]
  funext i
  have f : ‖v t i - p t i‖^2 ≤ mass (v t-p t) :=
    single_le_sum (f := fun j => ‖(v t-p t) j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith only [e,f]))

end KSVacuum.Physical.MicroEuler
