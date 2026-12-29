import KSVacuum.CoverKernelSemigroupIntegral

/-!
# Uniform kernel convergence implies strong convergence of the integral operators
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

open Function (uncurry)
variable {N : ℕ} {F G : FieldKernel (Edge N)}
  (h : Continuous (uncurry F)) (k : Continuous (uncurry G)) (u v : Hilbert N)

theorem output_difference :
    ‖output h v - output k v‖ ≤
      ‖Physical.wave N‖ * ‖complexKernel h - complexKernel k‖ * ‖v‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro U
  change ‖⟪row h U,v⟫_ℂ - ⟪row k U,v⟫_ℂ‖ ≤ _
  rw [← inner_sub_left]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  change ‖Physical.wave N ((complexKernel h).curry U) -
    Physical.wave N ((complexKernel k).curry U)‖ ≤ _
  rw [← map_sub]
  refine ((Physical.wave N).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun V =>
    (complexKernel h - complexKernel k).norm_coe_le_norm (U,V)

theorem operator_limit {Fₙ : ℕ → FieldKernel (Edge N)}
    (e : ∀ n, Continuous (uncurry (Fₙ n)))
    (t : TendstoUniformly (fun n => uncurry (Fₙ n)) (uncurry F) atTop) :
    Tendsto (fun n => operator (e n) v) atTop (𝓝 (operator h v)) := by
  have s : Tendsto (fun n => complexKernel (e n)) atTop (𝓝 (complexKernel h)) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (Complex.isometry_ofReal.uniformContinuous.comp_tendstoUniformly t)
  have a := ((tendsto_iff_norm_sub_tendsto_zero.mp s).const_mul ‖Physical.wave N‖).mul_const ‖v‖
  rw [mul_zero,zero_mul] at a
  have b : Tendsto (fun n => output (e n) v) atTop (𝓝 (output h v)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => output_difference (e n) h v) a)
  exact ((Physical.wave N).continuous.tendsto _).comp b

end KSVacuum.Physical.PW.Micro.Evolution
