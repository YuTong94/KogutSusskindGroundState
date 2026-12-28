import KSVacuum.YMProductDensity
import KSVacuum.NormalFactor
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The standard Gaussian as a density on Euclidean space
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal InnerProductSpace
namespace KSVacuum.Initialization

variable {ι : Type} [Fintype ι]

open Real

theorem density_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} {g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity (fun x => g (f x))).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,setLIntegral_map hs hg hf]

def unitDensity (x : EuclideanSpace ℝ ι) :=
  (√(2*π))⁻¹ ^ Fintype.card ι * exp (-‖x‖^2 / 2)

theorem unitDensity_prod (x : ι → ℝ) :
    ENNReal.ofReal (unitDensity (WithLp.toLp 2 x)) = ∏ i, gaussianPDF 0 1 (x i) := by
  simp only [gaussianPDF_def,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg (by intros; positivity),prod_mul_distrib,prod_const,card_univ,
    ← Real.exp_sum,← sum_div,Finset.sum_neg_distrib]
  simp [unitDensity,EuclideanSpace.norm_sq_eq]

theorem std_density :
    stdGaussian (EuclideanSpace ℝ ι) =
      volume.withDensity (fun x => ENNReal.ofReal (unitDensity x)) := by
  have p := PiLp.volume_preserving_toLp ι
  have m : Measurable (fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (unitDensity x)) := by
    unfold unitDensity
    fun_prop
  rw [← p.map_eq,← density_map _ p.measurable m]
  simp_rw [unitDensity_prod]
  have : SigmaFinite (volume.withDensity (gaussianPDF 0 1)) := by
    rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
    infer_instance
  rw [volume_pi,ProductLaw.piDensity _ _ (fun _ => measurable_gaussianPDF _ _)]
  simp_rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact map_pi_eq_stdGaussian.symm

end KSVacuum.Initialization
