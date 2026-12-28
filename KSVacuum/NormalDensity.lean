import KSVacuum.StandardDensity

/-!
# Exact square root of the joint Gaussian density
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal InnerProductSpace
namespace KSVacuum.Initialization

variable {ι : Type} [Fintype ι]

open Real
variable [DecidableEq ι] {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
  {l u : ℝ} (h : Range T l u)

def Range.jac (h : Range T l u) := |(LinearMap.det h.factor.toLinearMap)⁻¹|

def Range.amplitude (x : EuclideanSpace ℝ ι) :=
  √(h.jac * ((√(2*π))⁻¹ ^ Fintype.card ι)) * exp (-‖h.factor.symm x‖^2 / 4)

theorem Range.jac_pos : 0 < h.jac := abs_pos.mpr (inv_ne_zero h.factor.isUnit_det'.ne_zero)

theorem Range.amplitude_pos (x : EuclideanSpace ℝ ι) : 0 < h.amplitude x := by
  have j := h.jac_pos
  unfold amplitude
  positivity

theorem Range.continuous : Continuous h.amplitude := by
  have t : Continuous h.factor.symm := h.factor.symm.continuous_of_finiteDimensional
  unfold amplitude
  fun_prop

theorem Range.amplitude_sq (x : EuclideanSpace ℝ ι) :
    h.amplitude x ^ 2 = h.jac * unitDensity (h.factor.symm x) := by
  have j := h.jac_pos
  rw [amplitude,mul_pow,Real.sq_sqrt (by positivity),sq,← Real.exp_add,unitDensity,mul_assoc]
  rw [show ∀ a : ℝ, a/4+a/4=a/2 by intro; ring]

theorem Range.density : normal T =
    volume.withDensity (fun x => ENNReal.ofReal (h.amplitude x ^ 2)) := by
  let g := fun x => ENNReal.ofReal (unitDensity (h.factor.symm x))
  have hg : Measurable g := by
    have t : Continuous h.factor.symm := h.factor.symm.continuous_of_finiteDimensional
    unfold g unitDensity
    fun_prop
  have w := density_map (f := h.factor) volume h.factor.continuous_of_finiteDimensional.measurable hg
  simp only [g,LinearEquiv.symm_apply_apply] at w
  have q := Measure.map_linearMap_addHaar_eq_smul_addHaar volume h.factor.isUnit_det'.ne_zero
  change volume.map h.factor = ENNReal.ofReal h.jac • volume at q
  rw [← h.factor_map,std_density,w,q,withDensity_smul_measure,← withDensity_smul _ hg]
  congr 1
  funext x
  rw [h.amplitude_sq,ENNReal.ofReal_mul h.jac_pos.le]
  rfl

end KSVacuum.Initialization
