import KSVacuum.CoordinateShift

/-!
# Conditioning on an arbitrary event in the other coordinates
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

structure Free (i : I) (S : Set (I → ℝ)) : Prop where
  measurable : MeasurableSet S
  shift : ∀ x ∈ S, ∀ t : ℝ, x + Pi.single i t ∈ S

omit [Fintype I] in
theorem free_univ (i : I) : Free i Set.univ :=
  ⟨MeasurableSet.univ,fun _ _ _ => Set.mem_univ _⟩

namespace Free
variable (g : Free i S)
include g

theorem envelope (h : Potential L V) (z : ℝ) (ha : 0 ≤ a) (x : I → ℝ) :
    S.indicator (weight z V) x * exp (|x i| * a/z) ≤ charge z L a *
      (S.indicator (weight z V) (x + Pi.single i a) +
       S.indicator (weight z V) (x + Pi.single i (-a))) := by
  by_cases e : x ∈ S
  · simpa only [Set.indicator_of_mem e, Set.indicator_of_mem (g.shift x e a),
      Set.indicator_of_mem (g.shift x e (-a))] using h.both z x i ha
  · rw [Set.indicator_of_notMem e,zero_mul]
    have b (y : I → ℝ) : 0 ≤ S.indicator (weight z V) y :=
      Set.indicator_nonneg (fun _ _ => (weight_pos ..).le) _
    exact mul_nonneg (charge_pos ..).le (add_nonneg (b _) (b _))

theorem exponential (h : Potential L V) (hz : 0 < z) (ha : 0 ≤ a) :
    let f := S.indicator (weight z V)
    Integrable (fun x => f x * exp (|x i| * a/z)) ∧
      (∫ x, f x * exp (|x i| * a/z)) ≤ 2*charge z L a * ∫ x, f x := by
  intro f
  have m : Integrable f := (h.integrable hz).indicator g.measurable
  have p := m.comp_add_right (Pi.single i a)
  have n := m.comp_add_right (Pi.single i (-a))
  have b := (p.add n).const_mul (charge z L a)
  have w : Integrable (fun x => f x * exp (|x i| * a/z)) := by
    apply b.mono' (m.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    filter_upwards with x
    have d : 0 ≤ f x := Set.indicator_nonneg (fun y _ => (weight_pos z V y).le) x
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg d (exp_pos _).le)]
    exact g.envelope h z ha x
  refine ⟨w,(integral_mono w b (g.envelope h z ha)).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add p n,integral_add_right_eq_self,integral_add_right_eq_self]
  ring

end Free

end KSVacuum.Perturbed
