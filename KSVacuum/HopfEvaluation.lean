import KSVacuum.HopfTranslation
import KSVacuum.HopfGrid

/-!
# One-link evaluation controlled by Haar L² and the dimension of the cutoff
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Physical Physical.Tensor Physical.Test Finset
open scoped InnerProductSpace ComplexConjugate

variable {n k : ℕ} {f g : Functions₁}

theorem norm_integral {X : Type} [MeasurableSpace X] {μ : Measure X} (v : Lp ℂ 2 μ) :
    ‖v‖^2 = ∫ x, ‖v x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem wave_sq (f : Functions₁) : ‖toWave f‖^2 = ∫ q, ‖f q‖^2 ∂probability := by
  rw [norm_integral]
  apply integral_congr_ae
  have h : ⇑(toWave f) =ᵐ[probability] f := ContinuousMap.coeFn_toLp _ _
  filter_upwards [h] with q e
  rw [e]

theorem shift_sq (p : GroupQ) (f : Functions₁) : ‖toWave (shift p f)‖^2 = ‖toWave f‖^2 := by
  rw [wave_sq,wave_sq]
  exact integral_mul_right_eq_self (fun q => ‖f q‖^2) p

def trace (n : ℕ) (q : GroupQ) := ∑ i : Idx n, ‖phi i q‖^2

theorem trace_continuous (n : ℕ) : Continuous (trace n) :=
  continuous_finsetSum _ fun i _ => (phi i).continuous.norm.pow 2

theorem trace_mass (n : ℕ) :
    ∫ q, trace n q ∂probability = (Fintype.card (Idx n) : ℝ) := by
  have k (i : Idx n) : ∫ q, ‖phi i q‖^2 ∂probability = 1 := by
    rw [← wave_sq,phi_wave]
    change ‖basis n i‖^2 = 1
    rw [(basis n).orthonormal.norm_eq_one,one_pow]
  unfold trace
  have l (i : Idx n) : Continuous (fun q => ‖phi i q‖^2) := (phi i).continuous.norm.pow 2
  rw [integral_finsetSum _ (fun i _ => int_compact (l i))]
  simp [k]

theorem point_trace (hf : f ∈ polys n) (q : GroupQ) :
    ‖f q‖^2 ≤ ‖toWave f‖^2 * trace n q := by
  obtain ⟨z,hz⟩ := Physical.Tensor.expand hf
  have h : f = ∑ i, z i • phi i := by
    ext1 p
    simp only [sum_apply,smul_apply,smul_eq_mul,hz]
  have l : Orthonormal ℂ (fun i : Idx n => toWave (phi i)) := by
    simp_rw [phi_wave]
    exact (basis n).orthonormal.comp_linearIsometry (subspace n).subtypeₗᵢ
  have e : ‖toWave f‖^2 = ∑ i, ‖z i‖^2 := by
    rw [h,map_sum]
    simp only [map_smul]
    exact Initialization.synthesis_sq l z
  have b : ‖f q‖ ≤ ∑ i, ‖z i‖ * ‖phi i q‖ := by
    rw [hz]
    exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
  rw [e]
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)

theorem eval_bound (hf : f ∈ polys n) (q : GroupQ) :
    ‖f q‖ ≤ ((n:ℝ)+1)^2 * ‖toWave f‖ := by
  have k (p : GroupQ) : ‖f q‖^2 ≤ ‖toWave f‖^2 * trace n p := by
    have h := point_trace (shift_mem (p⁻¹*q) hf) p
    rw [shift_sq,show shift (p⁻¹*q) f p = f q by
      change f (p*(p⁻¹*q)) = _; rw [mul_inv_cancel_left]] at h
    exact h
  have l := integral_mono (μ := probability) (integrable_const _)
    ((int_compact (trace_continuous n)).const_mul _) k
  rw [integral_const,probReal_univ,one_smul,integral_const_mul,trace_mass] at l
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul,mul_comm _ (‖toWave f‖^2)]
  exact l.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Physical.Tensor.size n) (sq_nonneg _))

end KSVacuum.Quadrature.Hopf
