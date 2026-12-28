import KSVacuum.AdiabaticPowers

/-!
# The isolated ground line of a finite Hamiltonian

The Rayleigh inequalities supply a rank-one ground projection
and coercivity of the centered Hamiltonian on its complement.
-/

noncomputable section
open InnerProductSpace
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Adiabatic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : E →L[ℂ] E} {a g : ℝ} {v : E}

def center (H : E →L[ℂ] E) (a : ℝ) := H - a • (1 : E →L[ℂ] E)

def line (v : E) := rankOne ℂ v v

theorem center_apply (H : E →L[ℂ] E) (a : ℝ) (v : E) :
    center H a v = H v - (a:ℂ) • v := by
  rw [center,sub_apply,smul_apply,Complex.coe_smul]
  rfl

theorem line_apply (v z : E) : line v z = ⟪v,z⟫_ℂ • v := rankOne_apply _ _ _

structure IsGround (H : E →L[ℂ] E) (a g : ℝ) (v : E) : Prop where
  unit : ‖v‖ = 1
  symm : H.toLinearMap.IsSymmetric
  eigen : H v = (a:ℂ) • v
  lower : ∀ z, a * ‖z‖^2 ≤ (⟪z,H z⟫_ℂ).re
  higher : ∀ z, ⟪v,z⟫_ℂ = 0 → (a+g) * ‖z‖^2 ≤ (⟪z,H z⟫_ℂ).re

namespace IsGround

variable (h : IsGround H a g v)
include h

theorem line_norm : ‖line v‖ = 1 := by rw [line,norm_rankOne,h.unit,one_mul]

theorem fixes : line v v = v := by
  rw [line_apply,inner_self_eq_norm_sq_to_K,h.unit]
  simp

theorem idempotent : line v * line v = line v := by
  ext1 w
  change line v (line v w) = _
  rw [line_apply v w,map_smul,h.fixes]

theorem killed : center H a * line v = 0 := by
  ext1 w
  change center H a (line v w) = 0
  rw [line_apply,map_smul,center_apply,h.eigen,sub_self,smul_zero]

theorem kills : line v * center H a = 0 := by
  ext1 w
  change line v (center H a w) = 0
  have e : ⟪H v,w⟫_ℂ = ⟪v,H w⟫_ℂ := h.symm _ _
  rw [line_apply,center_apply,inner_sub_right,← e,h.eigen,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,sub_self,zero_smul]

theorem perp {w : E} (hw : line v w = 0) : ⟪v,w⟫_ℂ = 0 := by
  rw [line_apply] at hw
  exact (smul_eq_zero.mp hw).resolve_right (norm_ne_zero_iff.mp (by rw [h.unit]; norm_num))

theorem coercive {w : E} (hw : line v w = 0) :
    g * ‖w‖^2 ≤ (⟪w,center H a w⟫_ℂ).re := by
  rw [center_apply,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
  change _ ≤ (⟪w,H w⟫_ℂ - (a:ℂ) * (‖w‖:ℂ)^2).re
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re]
  linarith only [h.higher w (h.perp hw)]

end IsGround
end KSVacuum.Adiabatic
