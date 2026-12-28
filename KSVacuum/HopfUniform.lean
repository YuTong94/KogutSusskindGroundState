import KSVacuum.HopfMoments
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniformity of the squared radius by polynomial approximation
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

def radial := probability.map radius

instance : IsProbabilityMeasure radial := by
  constructor
  rw [radial,Measure.map_apply continuous_radius.measurable MeasurableSet.univ,preimage_univ,
    measure_univ]

theorem power_eq (n : ℕ) : (∫ x : I, (x:ℝ)^n ∂radial) = ∫ x : I, (x:ℝ)^n := by
  have e := integral_map (μ := probability) (f := fun x : I => (x:ℝ)^n) continuous_radius.measurable.aemeasurable
    (continuous_subtypeVal.pow n : Continuous (fun x : I => (x:ℝ)^n)).aestronglyMeasurable
  rw [radial,e,unit_integral (fun x => x^n),integral_pow,one_pow,zero_pow (by omega),sub_zero]
  exact moment n

theorem poly_eq (p : Polynomial ℝ) :
    (∫ x : I, p.eval (x:ℝ) ∂radial) = ∫ x : I, p.eval (x:ℝ) := by
  have k (q : Polynomial ℝ) : Continuous (fun x : I => q.eval (x:ℝ)) :=
    q.continuous.comp continuous_subtypeVal
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [integral_add (int_compact (k p)) (int_compact (k q)),
      integral_add (int_compact (k p)) (int_compact (k q)),hp,hq]
  | monomial n r =>
    simp only [Polynomial.eval_monomial,integral_const_mul,power_eq]

theorem near_poly (μ : Measure I) [IsProbabilityMeasure μ] (f : C(I,ℝ)) (p : Polynomial ℝ) :
    ‖(∫ x : I, p.eval (x:ℝ) ∂μ) - ∫ x, f x ∂μ‖ ≤ ‖p.toContinuousMapOn I - f‖ := by
  have k : Continuous (fun x : I => p.eval (x:ℝ)) := p.continuous.comp continuous_subtypeVal
  rw [← integral_sub (int_compact k)
    (int_compact f.continuous)]
  exact (norm_integral_le_of_norm_le_const
    (f := fun x : I => p.eval (x:ℝ)-f x) (μ := μ) (C := ‖p.toContinuousMapOn I - f‖)
    (ae_of_all _ fun x => (p.toContinuousMapOn I - f).norm_coe_le_norm x)).trans_eq
    (by rw [probReal_univ,mul_one])

theorem radial_eq : radial = volume := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(I,ℝ) := ⟨f,f.continuous⟩
  change (∫ x, g x ∂radial) = ∫ x, g x
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 g _ (half_pos hε)
  have h := near_poly radial g p
  rw [poly_eq,norm_sub_rev] at h
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∫ x : I, p.eval (x:ℝ)) _).trans
  exact (add_le_add h (near_poly volume g p)).trans (by linarith only [hp])

theorem radial_law : MeasurePreserving radius probability volume :=
  ⟨continuous_radius.measurable,radial_eq⟩

end KSVacuum.Quadrature.Hopf
