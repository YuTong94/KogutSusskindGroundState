import KSVacuum.EighthDegree

/-!
# Integrating a finite list through degree three with a controlled remainder
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {P : Fin 4 → ℝ → ℝ} {B C : ℝ}

def series (P : Fin 4 → ℝ → ℝ) (z v : ℝ) := ∑ j, z^j.val * P j v

def polynomial (P : Fin 4 → ℝ → ℝ) (z : ℝ) :=
  ∑ j, z^j.val * ∫ t in (0:ℝ)..1, P j t

theorem series_cont (p : ∀ j, Continuous (P j)) (z : ℝ) : Continuous (series P z) := by
  unfold series
  fun_prop

theorem integrate_series (p : ∀ j, Continuous (P j)) (z : ℝ) :
    (∫ t in (0:ℝ)..1, series P z t) = polynomial P z := by
  have k (j : Fin 4) (_ : j ∈ univ) :
      IntervalIntegrable (fun t => z^j.val * P j t) volume (0:ℝ) 1 :=
    (continuous_const.mul (p j)).intervalIntegrable _ _
  unfold series
  rw [intervalIntegral.integral_finsetSum k,polynomial]
  exact sum_congr rfl (fun _ _ => intervalIntegral.integral_const_mul ..)

theorem Potential.error (h : Potential L V) (hz : 0 < z) (hu : z ≤ 1)
    (e : ∀ x, |V x| ≤ B) (p : ∀ j, Continuous (P j))
    (d : ∀ v ∈ Set.Icc (0:ℝ) 1, Remainder z v L V (average z V v - series P z v) C) :
    |(∫ v in (0:ℝ)..1, average z V v) - polynomial P z| ≤ C*z^4 := by
  rw [← integrate_series p z,← intervalIntegral.integral_sub
    ((average_continuous h.cont e hz).intervalIntegrable 0 1)
    ((series_cont p z).intervalIntegrable 0 1),← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C*z^4) ?_).trans_eq
  · simp
  intro v hv
  rw [Real.norm_eq_abs]
  rw [Set.uIoc_of_le zero_le_one] at hv
  exact (d _ ⟨hv.1.le,hv.2⟩).bound h ⟨hv.1.le,hv.2⟩ hz hu

end KSVacuum.Perturbed
