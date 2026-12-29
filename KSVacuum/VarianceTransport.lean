import KSVacuum.VarianceMajorant

/-!
# Continuity and positivity of the full Gaussian integral up to both endpoints
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

def total (U : Fields I) (z t : ℝ) := integral z (test U z t)

theorem test_pos (U : Fields I) (z t : ℝ) (x : I → ℝ) : 0 < test U z t x :=
  solution_pos ..

namespace Data
variable (h : Data p U)
include h

theorem test_cont (z t : ℝ) : Continuous (test U z t) :=
  (h.solution_reg z t).smooth.continuous.comp
    (show Continuous (fun x : I → ℝ => radius t • x) by fun_prop)

theorem time_cont (z : ℝ) (x : I → ℝ) : Continuous (fun t => test U z t x) := by
  have a : Continuous (fun t : ℝ => (t,radius t • x)) :=
    continuous_id.prodMk (radius_cont.smul continuous_const)
  unfold test
  have w := (h.smooth_solution z).continuous.comp a
  simp only [Function.comp_def,Function.uncurry_apply_pair] at w
  exact w

theorem slope_cont (z t : ℝ) : Continuous (slope U z t) := by
  have a : Continuous (fun x : I → ℝ => radius t • x) := by fun_prop
  have d := fun i => ((h.solution_reg z t).derivative i).smooth.continuous.comp a
  exact ((h.change_reg z t).smooth.continuous.comp a).add (continuous_const.mul
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (d i)))

variable (v : CompactRange p) (hz : 0 < z)
include v hz

theorem test_valid (t : ℝ) : Valid z (test U z t) :=
  (h.solution_reg z t).sample v hz (radius t)

theorem total_pos (t : ℝ) : 0 < total U z t := by
  have a (x : I → ℝ) := mul_pos (test_pos U z t x) (density_pos z x)
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 0)
    ((h.test_cont z t).mul (density_cont z)) (h.test_valid v hz t)
    (fun x => (a x).le) (a 0).ne'

theorem total_cont : ContinuousOn (total U z) (Set.Icc 0 1) := by
  obtain ⟨B,_,b⟩ := family_bound v (h.smooth_solution z).continuous (h.solution_reg z)
  refine continuousOn_of_dominated (F := fun t x => test U z t x * density z x)
    (fun t _ => ((h.test_cont z t).mul (density_cont z)).aestronglyMeasurable)
    ?_ ((density_int I hz).const_mul B) ?_
  · intro t ht
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (density_pos ..)]
    exact mul_le_mul_of_nonneg_right (b t ht (radius t • x)) (density_pos ..).le
  exact Eventually.of_forall fun x => ((h.time_cont z x).mul continuous_const).continuousOn

end Data

end KSVacuum.Perturbed.Variance
