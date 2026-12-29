import KSVacuum.MicroEulerFreeDerivative
import KSVacuum.MicroBarrierTransport

/-!
# The angular Hessian of the free action on the diagonal
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}

theorem axis_length (i : Fin 3) : ‖Atlas.axisQ i‖ = 1 := by
  have h := congrArg norm (Atlas.axisQ_sq i)
  rw [norm_mul,norm_neg,norm_one] at h
  nlinarith [norm_nonneg (Atlas.axisQ i)]

theorem small_turn_length (q : GroupQ) (i : Fin 3) {t : ℝ} (h : |t| ≤ 2*Real.pi) :
    geodesic q (PW.Micro.turn i t q) = |t| := by
  have a : (t • Atlas.axisQ i).re = 0 := by
    rw [Quaternion.re_smul,show (Atlas.axisQ i).re = 0 by fin_cases i <;> rfl,smul_zero]
  have b : ‖t • Atlas.axisQ i‖ = |t| := by rw [norm_smul,axis_length,mul_one,Real.norm_eq_abs]
  rw [geodesic_comm,geodesic_round,map_mul,turn_repr,mul_assoc,← map_mul,
    mul_inv_cancel,map_one,mul_one,Atlas.gen,smul_comm t,
    round_exp a (b.trans_le h),b]

theorem sigma_turn (X : State N M) (e : SpatialEdge N M) (i : Fin 3) {t : ℝ}
    (h : |t| ≤ 2*Real.pi) : sigma X (turnAt e i t X) = 1/2*t^2 := by
  rw [sigma,sum_eq_single e]
  · rw [turnAt_self,small_turn_length _ _ h,sq_abs]
  · intro j _ b
    rw [turnAt_other b,geodesic_self]
    norm_num
  simp

theorem sigma_gradient_turn (X : State N M) (e : SpatialEdge N M) (i : Fin 3) :
    ∀ᶠ t in 𝓝 (0:ℝ), angular e i (sigma X) (turnAt e i t X) = t := by
  have a : (fun t => sigma X (turnAt e i t X)) =ᶠ[𝓝 (0:ℝ)] fun t => 1/2*t^2 := by
    filter_upwards [ball_mem_nhds (0:ℝ) (show 0 < 2*Real.pi by positivity)] with t ht
    exact sigma_turn X e i (by simpa only [mem_ball,Real.dist_eq,sub_zero] using
      (show dist t 0 ≤ 2*Real.pi from le_of_lt ht))
  filter_upwards [a.eventuallyEq_nhds] with t ht
  change Barrier.diff e i (sigma X) (turnAt e i t X) = t
  rw [Barrier.diff_turnAt,ht.deriv_eq]
  have d := (hasDerivAt_pow 2 t).const_mul (1/2:ℝ)
  rw [d.deriv]
  ring

theorem sigma_hessian (X : State N M) (e : SpatialEdge N M) (i : Fin 3) :
    angular e i (angular e i (sigma X)) X = 1 := by
  exact ((hasDerivAt_id' (0:ℝ)).congr_of_eventuallyEq (sigma_gradient_turn X e i)).deriv

end KSVacuum.Physical.MicroEuler
