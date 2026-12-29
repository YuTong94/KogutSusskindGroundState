import KSVacuum.CoverKernelMass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrating a uniformly summable family and exchanging summation with the integral
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open MeasureTheory

variable {X : Type} {F : ℝ → X → ℝ} {C : ℝ}

def mean (F : ℝ → X → ℝ) (x : X) := ∫ t in (0:ℝ)..1, F t x

theorem Mass.mean (h : ∀ t ∈ Set.Icc (0:ℝ) 1, Mass (F t) C)
    (v : ∀ x, IntervalIntegrable (fun t => F t x) volume 0 1) :
    Mass (Cover.mean F) C := by
  have p (x : X) : 0 ≤ Cover.mean F x :=
    intervalIntegral.integral_nonneg zero_le_one (fun t ht => (h t ht).nonneg x)
  have b (s : Finset X) : ∑ x ∈ s, Cover.mean F x ≤ C := by
    let f (x : X) (t : ℝ) := F t x
    have u (x : X) (_ : x ∈ s) : IntervalIntegrable (f x) volume 0 1 := v x
    change (∑ x ∈ s, ∫ t in (0:ℝ)..1, f x t) ≤ C
    rw [← intervalIntegral.integral_finsetSum u]
    have l (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ∑ x ∈ s, f x t ≤ C :=
      ((h t ht).summable.sum_le_tsum s (fun i _ => (h t ht).nonneg i)).trans (h t ht).bound
    have m : IntervalIntegrable (fun t => ∑ x ∈ s, f x t) volume 0 1 := by
      rw [show (fun t => ∑ x ∈ s, f x t) = ∑ x ∈ s, f x by ext t; rw [Finset.sum_apply]]
      exact IntervalIntegrable.sum s u
    have d := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      m (intervalIntegrable_const (c := C)) l
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using d
  exact ⟨p,summable_of_sum_le p b,Real.tsum_le_of_sum_le p b⟩

theorem mean_tsum [Countable X]
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, Mass (fun x => |F t x|) C)
    (v : ∀ x, IntervalIntegrable (fun t => F t x) volume 0 1) :
    (∑' x, mean F x) = ∫ t in (0:ℝ)..1, ∑' x, F t x := by
  have k := Mass.mean (F := fun t x => |F t x|) h (fun x => (v x).abs)
  have e : Summable (fun x => ∫ t in Set.Ioc (0:ℝ) 1, ‖F t x‖) := by
    simp only [Real.norm_eq_abs,← intervalIntegral.integral_of_le zero_le_one]
    exact k.summable
  simp only [mean,intervalIntegral.integral_of_le zero_le_one]
  exact integral_tsum_of_summable_integral_norm (F := fun x t => F t x)
    (fun x => (v x).1) e

end KSVacuum.Hessian.Cover
