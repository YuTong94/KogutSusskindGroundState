import KSVacuum.MicroEulerPower
import KSVacuum.MicroHeatTurn

/-!
# Angular Parseval identity in the radius-two quaternion metric
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {A B C : RealField N M} {p w v : RealPath N M} {z : SpeedField N M}
  {m r : ℝ}
open Haar

theorem moment_body (u w : ℍ) (i : Fin 3) :
    ⟪w,Atlas.gen i * u⟫ = ⟪w*star u,Atlas.gen i⟫ := by
  rw [real_inner_comm (Atlas.gen i * u) w,adj_right]

theorem imaginary_sum (q : ℍ) (h : q.re = 0) :
    ∑ i : Fin 3, (4 * ⟪q,Atlas.gen i⟫)^2 = 4*‖q‖^2 := by
  rw [← real_inner_self_eq_norm_sq,Quaternion.inner_def q q]
  simp [Fin.sum_univ_three,Quaternion.inner_def,Atlas.gen,Atlas.axisQ,h]
  ring

theorem axis_sum {u w : ℍ} (a : ‖u‖ = 1) (b : ⟪u,w⟫ = 0) :
    ∑ i : Fin 3, (4*⟪w,Atlas.gen i*u⟫)^2 = 4*‖w‖^2 := by
  have h : (w*star u).re = 0 := (real_inner_comm u w).trans b
  simp only [moment_body]
  rw [imaginary_sum _ h,norm_mul,norm_star,a,mul_one]

theorem turn_direction (q : GroupQ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => reprQ (PW.Micro.turn i t q)) (Atlas.gen i * reprQ q) 0 := by
  let := NormedAlgebra.restrictScalars ℚ ℝ ℍ
  simp only [turn_repr]
  simpa using (hasDerivAt_exp_smul_const (Atlas.gen i) (0:ℝ)).mul_const (reprQ q)

theorem Rate.orthogonal (x : Rate p w) (b : ∀ t e, ‖p t e‖ = 1)
    (t : I) (e : SpatialEdge N M) : ⟪p t e,w t e⟫ = 0 := by
  have d := x.map (ContinuousLinearMap.proj e : RealField N M →L[ℝ] ℍ) t
  have c := d.inner ℝ d
  rw [extend_val,post_apply,post_apply] at c
  have y : (fun s => ⟪extend (post (ContinuousLinearMap.proj e : RealField N M →L[ℝ] ℍ) p) s,
      extend (post (ContinuousLinearMap.proj e : RealField N M →L[ℝ] ℍ) p) s⟫) =
      fun _ => (1:ℝ) := by
    funext s
    rw [real_inner_self_eq_norm_sq]
    exact (congrArg (· ^ 2) (b (Set.projIcc 0 1 zero_le_one s) e)).trans (one_pow _)
  rw [y] at c
  have z := UniqueDiffWithinAt.eq_deriv I (uniqueDiffOn_Icc zero_lt_one t t.2) c
    (hasDerivAt_const (t:ℝ) (1:ℝ)).hasDerivWithinAt
  change ⟪p t e,w t e⟫ + ⟪w t e,p t e⟫ = 0 at z
  rw [real_inner_comm (p t e) (w t e)] at z
  linarith only [z]

end KSVacuum.Physical.MicroEuler
