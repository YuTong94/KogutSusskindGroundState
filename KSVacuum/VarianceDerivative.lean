import KSVacuum.VarianceDomination

/-!
# Interchanging differentiation and integration, then cancelling the singular scaling factor
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

namespace Data
variable (h : Data p U) (v : CompactRange p) (hz : 0 < z) (hu : z ≤ 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1)
include h v hz hu ht

theorem under_integral :
    HasDerivAt (total U z) (integral z (slope U z t)) t := by
  obtain ⟨S,b,l,G,g,a⟩ := h.majorant v hz hu ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x => test U z u x * density z x)
    (F' := fun u x => slope U z u x * density z x)
    b (Eventually.of_forall fun u =>
      ((h.test_cont z u).mul (density_cont z)).aestronglyMeasurable)
    (h.test_valid v hz t)
    ((h.slope_cont z t).mul (density_cont z)).aestronglyMeasurable
    (Eventually.of_forall a) g ?_).2
  exact Eventually.of_forall fun x u hu' =>
    (h.test_deriv z (l hu').2 x).mul_const _

theorem total_derivative :
    HasDerivAt (total U z) (integral z (fun x => -residual U z t (radius t • x) *
      test U z t x)) t := by
  have a := (h.change_reg z t).sample v hz (radius t)
  have b := (h.solution_reg z t).dilation_valid v hz hu (radius t)
  have c := ((h.solution_reg z t).laplacian.sample v hz (radius t)).scale (-z/2)
  have e : (fun x => -residual U z t (radius t • x) * test U z t x) =
      fun x => change U z t (radius t • x) + (-z/2)*lap (solution U z t) (radius t • x) :=
    funext fun x => (h.equation z t (radius t • x)).symm
  have y := h.under_integral v hz hu ht
  unfold slope at y
  rw [integral_add' a (b.scale _),integral_scale,(h.solution_reg z t).trace v hz hu] at y
  rw [e,integral_add' a c,integral_scale]
  convert y using 1
  unfold shrink
  have r := (radius_pos ht.2).ne'
  field_simp

end Data

end KSVacuum.Perturbed.Variance
