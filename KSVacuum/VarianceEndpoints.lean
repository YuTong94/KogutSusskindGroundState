import KSVacuum.VarianceLogarithm

/-!
# Endpoint normalization and the first two total coefficients
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

def polynomial (U : Fields I) (z : ℝ) := cubic z (order U 1) 0

theorem total_zero (U : Fields I) (z : ℝ) :
    total U z 0 = ∫ x, weight z (cubic z U) x := by
  apply integral_congr_ae
  filter_upwards with x
  simp only [test,radius,sub_zero,sqrt_one,one_smul,solution,flow_zero,density,weight,
    ← exp_add]
  congr 1
  ring

theorem total_one (U : Fields I) (hz : 0 < z) :
    total U z 1 = exp (-polynomial U z) * (√(2*π*z))^Fintype.card I := by
  rw [← mass_zero I (fun _ => 0) hz,mass_eq,total,integral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [test,radius,sub_self,sqrt_zero,zero_smul,solution,polynomial,flow,
    density,zero_mul]

theorem polynomial_eq (U : Fields I) (z : ℝ) :
    polynomial U z = ∑ n ∈ range 4, z^n * ∑ s ∈ range (n+1), coeff U s (n-s) 0 := by
  norm_num [polynomial,order,cubic,layer,sum_range_succ]

theorem first_order (U : Fields I) (x : I → ℝ) : order U 1 0 x = U 0 x := by
  norm_num [order,cubic,layer,initial]

theorem second_order (U : Fields I) (x : I → ℝ) :
    order U 1 1 x = U 1 x + (lap (U 0) x - join (U 0) (U 0) x)/2 := by
  have e := recursion U 0 0 x
  norm_num [order,cubic,layer,initial,sum_range_succ] at e ⊢
  linarith

end KSVacuum.Perturbed.Variance
