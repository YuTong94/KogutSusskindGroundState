import KSVacuum.RectFillLog

/-!
# A uniform quadratic bound for the defect of additivity of the cutoff logarithm
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Metric Finset Real

def cutoff (q : ℍ) : Color := fun i => component i q

def defect (z : ℍ × ℍ) : Color := cutoff (z.1*z.2) - cutoff z.1 - cutoff z.2

theorem cutoff_smooth (n : ℕ) : ContDiff ℝ n cutoff :=
  contDiff_pi.mpr fun i => component_smooth i n

theorem defect_smooth (n : ℕ) : ContDiff ℝ n defect :=
  (((cutoff_smooth n).comp (contDiff_fst.mul contDiff_snd)).sub
    ((cutoff_smooth n).comp contDiff_fst)).sub ((cutoff_smooth n).comp contDiff_snd)

theorem cutoff_one : cutoff 1 = 0 := funext component_one

theorem at_one (a : ℍ) : defect (a,1) = 0 ∧ defect (1,a) = 0 := by
  simp [defect,cutoff_one]

theorem derivative_axis (Z : ℍ × ℍ) (g : ∀ t : ℝ, defect (1 + t • Z) = 0) :
    fderiv ℝ defect 1 Z = 0 := by
  have h := ((defect_smooth 1).differentiable (by norm_num) 1).hasFDerivAt
  have u := ((hasDerivAt_id (0:ℝ)).smul_const Z).const_add (1:ℍ × ℍ)
  have v := h.comp_hasDerivAt_of_eq 0 u (by simp)
  simp only [Function.comp_def,id_eq,one_smul,g] at v
  exact v.unique (hasDerivAt_const _ _)

theorem derivative_zero : fderiv ℝ defect 1 = 0 := by
  apply ContinuousLinearMap.ext
  intro Z
  have a := derivative_axis (Z.1,0) (fun t => by
    change defect (1 + t • Z.1,1 + t • (0:ℍ)) = 0
    rw [smul_zero,add_zero]
    exact (at_one _).1)
  have b := derivative_axis (0,Z.2) (fun t => by
    change defect (1 + t • (0:ℍ),1 + t • Z.2) = 0
    rw [smul_zero,add_zero]
    exact (at_one _).2)
  have e : (Z.1,(0:ℍ)) + (0,Z.2) = Z := by simp
  exact (congrArg (fderiv ℝ defect 1) e).symm.trans
    (by rw [map_add,a,b,add_zero]; rfl)

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
