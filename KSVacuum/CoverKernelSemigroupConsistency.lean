import KSVacuum.CoverKernelSemigroupGenerator
import KSVacuum.CoverKernelSemigroupDoubling

/-!
# Convergence to the predicted exponential on an eigenstate
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

open Scalar
variable {N : ℕ} (hn : 0 < N) {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
  (V : Scalar N) (p : ∀ U, 0 ≤ V U) {v w : Hilbert N}
variable {r : ℝ} {d : ℕ → ℝ} (h : ∀ k, 0 < d k)
  (hd : Tendsto d atTop (𝓝 0))

include hn

include hd in
theorem step_error (e : IsLevel a V r v) :
    Tendsto (fun k => (d k)⁻¹ * ‖advance ha (h k) V v - exp (-d k*r) • v‖) atTop (𝓝 0) := by
  have j := (Problem.slope_limit h hd r).smul (tendsto_const_nhds (x := v))
  have t := (j.sub (step_derivative hn ha V h hd e)).norm
  rw [sub_self,norm_zero] at t
  refine t.congr' (Eventually.of_forall fun k => ?_)
  dsimp only [Problem.heatSlope]
  rw [mul_smul,sub_smul,one_smul,← smul_sub,sub_sub_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (h k).le)]

include p in
theorem evolve_limit (hr : 0 ≤ r) (e : IsLevel a V r v) :
    Tendsto (fun n => evolve ha hs V n v) atTop (𝓝 (exp (-s*r) • v)) := by
  let d := fun n : ℕ => s / 2^n
  have h (n : ℕ) : 0 < d n := by unfold d; positivity
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have t := (step_error hn ha V h hd e).const_mul s
  rw [mul_zero] at t
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t
  rw [← mul_assoc,show s * (d n)⁻¹ = 2^n from by unfold d; field_simp]
  exact evolve_error hn ha hs V p hr n v

end KSVacuum.Physical.PW.Micro.Evolution
