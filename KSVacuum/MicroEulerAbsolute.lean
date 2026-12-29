import KSVacuum.MicroEulerRate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Absolute continuity of velocities and inner products for finite-action competitors
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p w : C(I,E)}

theorem Rate.absolute (d : Rate p w) : AbsolutelyContinuousOnInterval (extend p) 0 1 := by
  suffices LipschitzOnWith ‖w‖₊ (extend p) (Set.uIcc 0 1) from
    this.absolutelyContinuousOnInterval
  rw [Set.uIcc_of_le zero_le_one]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change dist (extend p (⟨x,hx⟩ : I)) (extend p (⟨y,hy⟩ : I)) ≤
    ‖w‖ * dist x y
  rw [extend_val,extend_val]
  rcases le_total x y with h|h
  · rw [dist_comm,dist_eq_norm_sub,Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact d.change ⟨x,hx⟩ ⟨y,hy⟩ h
  rw [dist_eq_norm_sub,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
  exact d.change ⟨y,hy⟩ ⟨x,hx⟩ h

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {u v : ℝ → F}

omit [InnerProductSpace ℝ F] in
theorem absolute_norm_sq (a : AbsolutelyContinuousOnInterval u 0 1) :
    AbsolutelyContinuousOnInterval (fun t => ‖u t‖^2) 0 1 := by
  have b := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval a
  simp only [sq]
  exact b.mul b

theorem absolute_inner (a : AbsolutelyContinuousOnInterval u 0 1)
    (b : AbsolutelyContinuousOnInterval v 0 1) :
    AbsolutelyContinuousOnInterval (fun t => ⟪u t,v t⟫) 0 1 := by
  have e : (fun t => ⟪u t,v t⟫) = fun t =>
      (1/2:ℝ)*(‖u t‖^2 + ‖v t‖^2 - ‖u t-v t‖^2) := by
    funext t
    rw [norm_sub_sq_real]
    ring
  rw [e]
  exact (((absolute_norm_sq a).add (absolute_norm_sq b)).sub
    (absolute_norm_sq (a.sub b))).const_mul _

end KSVacuum.Physical.MicroEuler
