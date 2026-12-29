import KSVacuum.ExponentialDensityCross

/-!
# Three-dimensional determinant of a spin map with a radial rank-one correction
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

variable (x y : Color) (i : Fin 3)

theorem along_units (v : Color →L[ℝ] ℝ) :
    v x = x 0 * v (unit 0) + x 1 * v (unit 1) + x 2 * v (unit 2) := by
  have e : ∑ i : Fin 3, x i • unit i = x := by
    ext j
    simp [unit,Pi.single_apply]
  have a := congrArg v e.symm
  rw [map_sum,Fin.sum_univ_three,map_smul,map_smul,map_smul] at a
  exact a

theorem spin_det (a b : ℝ) (v : Color →L[ℝ] ℝ) (T : Color →L[ℝ] Color)
    (h : ∀ y i, T y i = a * y i + b * spin x y i + v y * x i) :
    T.det = (a^2 + b^2 * (x 0^2 + x 1^2 + x 2^2)) * (a + v x) := by
  change T.toLinearMap.det = _
  have m (i j : Fin 3) : LinearMap.toMatrix' T.toLinearMap i j =
      a * unit j i + b * spin x (unit j) i + v (unit j) * x i := by
    rw [LinearMap.toMatrix'_apply]
    exact h _ _
  rw [← LinearMap.det_toMatrix',Matrix.det_fin_three,along_units x v]
  simp [m,spin,unit]
  ring

theorem linkJac_nonzero (h : x ≠ 0) : linkJac x = s x ^ 2 := by
  rw [linkJac,spin_det x (c x * s x) (s x^2/2) (radialTerm x) _
    (fun y i => move_spin x y i h),half_square,radial_term x h,mul_one]
  linear_combination s x^2 * scaled_identity x h

theorem linkJac_formula : linkJac x = Real.sinc (half x) ^ 2 := by
  by_cases h : x = 0
  · simp [h,half]
  rw [linkJac_nonzero x h,Real.sinc_of_ne_zero (half_positive x h).ne']
  rfl

end KSVacuum.Atlas.ExponentialDensity
