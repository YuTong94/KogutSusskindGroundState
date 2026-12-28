import KSVacuum.NormalDensity

/-!
# Rotation of two independent standard Gaussians

We work on the ordinary product measurable space. Parseval applied to
the two restrictions of a real functional gives the characteristic
function identity without any product norm convention.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
open scoped InnerProductSpace
namespace KSVacuum.Gaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open ContinuousLinearMap

abbrev pair (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] :=
  (stdGaussian E).prod (stdGaussian E)

def spin (t : ℝ) : E × E →L[ℝ] E × E :=
  (cos t • fst ℝ E E + sin t • snd ℝ E E).prod
    (-sin t • fst ℝ E E + cos t • snd ℝ E E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem spin_apply (t : ℝ) (u : E × E) :
    spin t u = (cos t • u.1 + sin t • u.2, -sin t • u.1 + cos t • u.2) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem spin_sq (t : ℝ) (L : StrongDual ℝ (E × E)) (x : E) :
    L (spin t (x,0)) ^ 2 + L (spin t (0,x)) ^ 2 =
      L (x,0) ^ 2 + L (0,x) ^ 2 := by
  have e (a b : ℝ) : L (a • x,b • x) = a * L (x,0) + b * L (0,x) := by
    rw [show (a • x,b • x) = a • (x,(0:E)) + b • ((0:E),x) by ext <;> simp]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  simp only [spin_apply,smul_zero,zero_add,add_zero,e]
  linear_combination (L (x,0)^2 + L (0,x)^2) * sin_sq_add_cos_sq t

theorem spin_law (t : ℝ) : MeasurePreserving (spin t) (pair E) (pair E) := by
  refine ⟨(spin t).continuous.measurable,Measure.ext_of_charFunDual ?_⟩
  funext L
  let b := stdOrthonormalBasis ℝ E
  rw [charFunDual_map,charFunDual_prod,charFunDual_prod]
  simp only [charFunDual_stdGaussian,← Complex.exp_add,← add_div,← neg_add,← Complex.ofReal_pow,
    ← Complex.ofReal_add,b.norm_dual,← sum_add_distrib]
  congr 4
  exact sum_congr rfl fun i _ => spin_sq t L (b i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem spin_deriv (u : E × E) (t : ℝ) :
    HasDerivAt (fun a => (spin a u).1) (spin t u).2 t :=
  ((hasDerivAt_cos t).smul_const u.1).add ((hasDerivAt_sin t).smul_const u.2)

end KSVacuum.Gaussian
