import KSVacuum.HopfLattice
import KSVacuum.CompressionAccuracy

/-!
# A joint realization bounds the two compressed multiplier operators
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open scoped InnerProductSpace

variable {E H F W : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  (U : E →ₗᵢ[ℂ] H) (J : E →ₗᵢ[ℂ] F) (R : H →ₗᵢ[ℂ] W) (L : F →ₗᵢ[ℂ] W)
  {A : H →L[ℂ] H} {D : F →L[ℂ] F} {K : W →L[ℂ] W} {B δ ε : ℝ}

omit [CompleteSpace W] in
theorem coupling_bound (hB : 0 ≤ B) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (k : ‖K‖ ≤ B) (co : ∀ v, ‖R (U v) - L (J v)‖ ≤ δ * ‖v‖)
    (d : ∀ v, L (D v) = K (L v)) (a : ∀ v, ‖K (R v)-R (A v)‖ ≤ ε * ‖v‖) :
    ‖sandwich J D - sandwich U A‖ ≤ 2*δ*B+ε := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity)
  intro w v hw hv
  have h (x : W) : ‖K x‖ ≤ B * ‖x‖ :=
    (K.le_opNorm _).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))
  have x := (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul (co v) (h (L (J w))) (norm_nonneg _) (by positivity))
  have y := (norm_inner_le_norm (𝕜 := ℂ) (R (U v)) _).trans (mul_le_mul_of_nonneg_left
    ((h _).trans (mul_le_mul_of_nonneg_left (co w) hB)) (norm_nonneg _))
  have z := (norm_inner_le_norm (𝕜 := ℂ) (R (U v)) _).trans
    (mul_le_mul_of_nonneg_left (a (U w)) (norm_nonneg _))
  rw [L.norm_map,J.norm_map,hw,hv,mul_one,mul_one] at x
  rw [R.norm_map,U.norm_map,hv,hw,one_mul,mul_one,map_sub K] at y
  rw [R.norm_map,U.norm_map,U.norm_map,hw,hv,one_mul,mul_one] at z
  rw [inner_re_symm,sub_apply,inner_sub_right,sandwich_right,sandwich_right,
    ← L.inner_map_map,← R.inner_map_map (U v),d]
  apply (RCLike.re_le_norm _).trans
  rw [inner_sub_left,norm_sub_rev] at x
  rw [inner_sub_right,norm_sub_rev] at y
  rw [inner_sub_right] at z
  apply (norm_sub_le_norm_sub_add_norm_sub _ ⟪R (U v),K (R (U w))⟫_ℂ _).trans
  refine (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add x y)) z).trans_eq ?_
  ring

end KSVacuum.Quadrature.Hopf
