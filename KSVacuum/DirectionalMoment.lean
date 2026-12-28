import KSVacuum.SecantEnergy

/-!
# Integrating the square of a random directional derivative
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
open scoped InnerProductSpace
namespace KSVacuum.Gaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  {f : E → ℂ}

def gradientSq (f : E → ℂ) (x : E) := ∑ i, ‖fderiv ℝ f x (b i)‖^2

def directional (f : E → ℂ) (u : E × E) := ‖fderiv ℝ f u.1 u.2‖^2

theorem square_moment (L : StrongDual ℝ E) :
    (∫ y, (L y)^2 ∂stdGaussian E) = ∑ i, (L (b i))^2 := by
  rw [← variance_of_integral_eq_zero L.continuous.aemeasurable
    (integral_strongDual_stdGaussian L),variance_dual_stdGaussian,b.norm_dual]

theorem gradient_moment (f : E → ℂ) (x : E) :
    (∫ y, directional f (x,y) ∂stdGaussian E) = gradientSq b f x := by
  let L := Complex.reCLM.comp (fderiv ℝ f x)
  let M := Complex.imCLM.comp (fderiv ℝ f x)
  have e (y : E) : ‖fderiv ℝ f x y‖^2 = L y ^ 2 + M y ^ 2 :=
    sub_eq_iff_eq_add'.mp (Complex.sq_norm_sub_sq_re _)
  have a (K : StrongDual ℝ E) : Integrable (fun y => K y ^ 2) (stdGaussian E) :=
    (IsGaussian.memLp_two_id.continuousLinearMap_comp K).integrable_sq
  simp only [directional,gradientSq,e]
  rw [integral_add (a L) (a M),square_moment b L,square_moment b M,sum_add_distrib]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem directional_cont (h : ContDiff ℝ 1 f) : Continuous (directional f) :=
  (h.continuous_fderiv_apply (by norm_num)).norm.pow _

theorem directional_int (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    Integrable (directional f) (pair E) := by
  let b := stdOrthonormalBasis ℝ E
  refine (integrable_prod_iff (directional_cont h).aestronglyMeasurable).2
    ⟨ae_of_all _ (fun x => (IsGaussian.memLp_two_id.continuousLinearMap_comp
      (fderiv ℝ f x)).norm.integrable_sq),?_⟩
  simp only [show ∀ u, ‖directional f u‖ = directional f u from
    fun _ => norm_of_nonneg (sq_nonneg _),gradient_moment b,gradientSq]
  apply integrable_finsetSum
  intro i _
  have c : Continuous (fun x => fderiv ℝ f x (b i)) :=
    (h.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact (c.memLp_of_hasCompactSupport ((k.fderiv ℝ).comp_left
    (g := fun L : E →L[ℝ] ℂ => L (b i)) rfl)).norm.integrable_sq

theorem directional_eq (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    (∫ u, directional f u ∂pair E) = ∫ x, gradientSq b f x ∂stdGaussian E := by
  rw [integral_prod _ (directional_int h k)]
  simp_rw [gradient_moment b]

end KSVacuum.Gaussian
