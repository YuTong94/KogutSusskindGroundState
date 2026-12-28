import KSVacuum.PhaseClose
import KSVacuum.Sandwich

/-!
# Comparing quantum output probabilities

An effect gives one outcome of a binary measurement. Bounds for every
effect give the operational trace distance. We keep unnormalized
vectors so that each outcome probability includes the branch weight.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum.Measurement

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {x y : E} {b : ℝ}

theorem apply_contract {T : E →L[ℂ] F} (h : ‖T‖ ≤ 1) (x : E) : ‖T x‖ ≤ ‖x‖ :=
  (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) h)

omit [InnerProductSpace ℂ E] in
theorem mass_diff (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x-y‖ ≤ b) :
    |‖x‖^2-‖y‖^2| ≤ 2*b := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖)]
  exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le _ _).trans h) (abs_nonneg _) (by norm_num)

structure Effect (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  op : E →L[ℂ] E
  bound : ‖op‖ ≤ 1
  positive : ∀ v, 0 ≤ (⟪v,op v⟫_ℂ).re

namespace Effect
variable (D : Effect E)

def value (x : E) := (⟪x,D.op x⟫_ℂ).re

theorem range (x : E) : 0 ≤ D.value x ∧ D.value x ≤ ‖x‖^2 :=
  ⟨D.positive x,(Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (apply_contract D.bound x) (norm_nonneg _)).trans_eq (sq _).symm))⟩

theorem scale (z : ℂ) (x : E) : D.value (z • x) = ‖z‖^2 * D.value x := by
  rw [value,value,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,RCLike.conj_mul]
  change (((‖z‖:ℂ)^2) * _).re = _
  rw [← Complex.ofReal_pow,Complex.re_ofReal_mul]

theorem difference (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x-y‖ ≤ b) :
    |D.value x-D.value y| ≤ 2*b := by
  have a : ‖⟪x-y,D.op x⟫_ℂ‖ ≤ b := (norm_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ((apply_contract D.bound _).trans hx)).trans h)
  have c : ‖⟪y,D.op (x-y)⟫_ℂ‖ ≤ b := (norm_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hy).trans ((apply_contract D.bound _).trans h))
  have e : ⟪x,D.op x⟫_ℂ - ⟪y,D.op y⟫_ℂ = ⟪x-y,D.op x⟫_ℂ + ⟪y,D.op (x-y)⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    abel
  rw [value,value,← Complex.sub_re,e,two_mul]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add a c))

theorem phase_close (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : PhaseClose x y b) :
    |D.value x-D.value y| ≤ 2*b := by
  obtain ⟨c,hc,k⟩ := h
  have a := D.difference (by rw [norm_smul,hc,hx,one_mul]) hy.le k
  rwa [D.scale,hc,one_pow,one_mul] at a

variable [CompleteSpace E] [CompleteSpace F]

def restrictTo (U : F →ₗᵢ[ℂ] E) : Effect F where
  op := sandwich U D.op
  bound := (sandwich_bound _ _).trans D.bound
  positive v := by rw [sandwich_right]; exact D.positive _

theorem restrict_value (U : F →ₗᵢ[ℂ] E) (v : F) :
    (D.restrictTo U).value v = D.value (U v) := by
  rw [value,value,restrictTo,sandwich_right]

end Effect
end KSVacuum.Measurement
