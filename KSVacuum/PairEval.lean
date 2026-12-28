import KSVacuum.RingMeasure
import Mathlib.Probability.Independence.Basic

/-!
# The reference law at any two distinct times of the ring
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace KSVacuum.TimeRing

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}

theorem eval_pair {i j : Fin n} (h : i ≠ j) :
    MeasurePreserving (fun z : Paths Ω n => (z i,z j)) (base μ n) (μ.prod μ) := by
  have k : iIndepFun (fun i : Fin n => fun z : Paths Ω n => z i) (base μ n) :=
    iIndepFun_pi (Ω := fun _ => Ω) (X := fun _ => id) (μ := fun _ => μ)
      (fun _ => aemeasurable_id)
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),?_⟩
  have e (i : Fin n) : (base μ n).map (fun z => z i) = μ :=
    (measurePreserving_eval (fun _ => μ) i).map_eq
  exact ((k.indepFun h).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).trans (congrArg₂ Measure.prod (e i) (e j))

theorem rotate_ne (hn : 2 ≤ n) (i : Fin n) : i ≠ finRotate n i := by
  cases n with
  | zero => omega
  | succ n =>
    by_cases hi : i = Fin.last n
    · subst i
      rw [finRotate_last]
      simp only [ne_eq,Fin.ext_iff,Fin.val_last,Fin.val_zero]
      omega
    exact (lt_finRotate_iff_ne_last i).mpr hi |>.ne

end KSVacuum.TimeRing
