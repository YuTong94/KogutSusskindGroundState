import KSVacuum.VarianceRootLabelledRegular

/-!
# Every physical mixed chart supplies the regularity hypotheses of the flat jet calculation
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {E A J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype A] [Fintype J] [DecidableEq J] {G : Hessian.Grid J}
  {k : ℕ} {H V α c U R D : ℝ} {K L : ℕ → ℝ} {T : E → (J → ℝ) → ℝ}
  (a : MixedChart G H α c U V R D k K L T) (h : 0 < H) (q : (A → ℝ) →L[ℝ] E)

namespace MixedChart
include a h

omit [Fintype A] in
theorem regular_tangent :
    forwardJac R (T ∘ q) 0 = CFC.sqrt (meanMatrix R (T ∘ q) 0) := by
  change jacD (chart (averaged R (T (q 0)))) 0 = CFC.sqrt (averaged R (T (q 0)) 0)
  rw [map_zero]
  have e := mem_ball_self (x := (0:E)) h
  have b := mem_ball_self (x := (0:J → ℝ)) (half_pos a.radius)
  apply jac_at_zero ((a.smooth_free e b).differentiableAt (by simp))
  intro i j
  have d := ((a.principal e b).matrix_entry i j).smooth.comp
    (f := fun y : J → ℝ => ((0:E),y)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  exact d.differentiableAt (by simp)

omit [Fintype A] in
theorem regular_origin : reverseMap R (T ∘ q) 0 = 0 := by
  change back (chart (averaged R (T (q 0)))) (closedBall 0 (R/2)) 0 = 0
  rw [map_zero]
  have b := a.well 0 (mem_ball_self h)
  have e := back_eq (b.averaged_family.inverse (contractions a.radius.le a.small).2).1
    (mem_closedBall_self (half_pos a.radius).le)
  rwa [Hessian.chart_zero] at e

omit [Fintype A] in
theorem regular_solves :
    forwardMap R (T ∘ q) ∘ substituteFree (reverseMap R (T ∘ q)) =ᶠ[𝓝 0]
      fun y => y ∘ Sum.inl := by
  have d : 0 < clipRadius V α c U R k :=
    (a.well 0 (mem_ball_self h)).averaged_family.cutScale_pos (half_pos a.radius)
  filter_upwards [asPair_near (J := J) q (half_pos d) h] with y hy
  exact (a.solves hy.1 hy.2).2

theorem germ [CompleteSpace E] (e : Coordinates.point R (T 0) = 0) : MorseGerm R (T ∘ q) := by
  have z := mem_ball_self (x := (0:E)) h
  have d : 0 < clipRadius V α c U R k :=
    (a.well _ z).averaged_family.cutScale_pos (half_pos a.radius)
  have w := (a.inverse z (mem_ball_self (half_pos d))).smooth
  refine ⟨by simpa only [mixedMin,Function.comp_apply,map_zero] using e,a.regular_radial h q,
    a.regular_average h q,a.regular_tangent h q,a.regular_segment h q,?_,
    a.regular_origin h q,a.regular_solves h q⟩
  have u : ContDiffAt ℝ ∞ (inverseAt R T) (asPair q J 0) := by rw [map_zero]; exact w
  exact u.comp 0 (asPair q J).contDiff.contDiffAt

end MixedChart

end KSVacuum.Perturbed.Variance.Roots
