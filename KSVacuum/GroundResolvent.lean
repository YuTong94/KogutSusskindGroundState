import KSVacuum.SpectralLine

/-!
# The reduced resolvent on a finite-dimensional gapped ground line

Invert A+P, then subtract P. The complement inequality bounds the
result by 1/g exactly, irrespective of the dimension.
-/

noncomputable section
open Module
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Adiabatic

theorem reduced_of_inverse {B : Type*} [Ring B] {A P T : B}
    (pp : P*P=P) (ap : A*P=0) (pa : P*A=0)
    (e : T*(A+P)=1) (f : (A+P)*T=1) : Reduced A P (T-P) := by
  have p : P*T=P := by
    have k := congrArg (P * ·) f
    rwa [← mul_assoc,mul_add,pa,pp,zero_add,mul_one] at k
  have q : T*P=P := by
    have k := congrArg (· * P) e
    rwa [mul_assoc,add_mul,ap,pp,zero_add,one_mul] at k
  rw [mul_add,q] at e
  rw [add_mul,p] at f
  exact ⟨pp,ap,pa,by rw [mul_sub,p,pp,sub_self],by rw [sub_mul,q,pp,sub_self],
    by rw [mul_sub,ap,sub_zero]; exact eq_sub_of_add_eq f,
    by rw [sub_mul,pa,sub_zero]; exact eq_sub_of_add_eq e⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : E →L[ℂ] E} {a g : ℝ} {v : E}

namespace IsGround
variable (h : IsGround H a g v) (hg : 0 < g)
include h hg

theorem shifted_injective : Function.Injective (center H a + line v) := by
  have hz (w : E) (hw : (center H a + line v) w = 0) : w = 0 := by
    have k := congrArg (line v) hw
    have p : line v w = 0 := by
      change (line v * (center H a + line v)) w = line v 0 at k
      rwa [mul_add,h.kills,h.idempotent,zero_add,map_zero] at k
    rw [add_apply,p,add_zero] at hw
    have l := h.coercive p
    rw [hw,inner_zero_right,Complex.zero_re] at l
    by_contra ne
    exact (mul_pos hg (sq_pos_of_pos (norm_pos_iff.mpr ne))).not_ge l
  exact fun y z e => sub_eq_zero.mp (hz (y-z) (by rw [map_sub,e,sub_self]))

theorem reduced_exists [FiniteDimensional ℂ E] :
    ∃ R, Reduced (center H a) (line v) R := by
  let F := (center H a + line v).toLinearMap
  have i : Function.Injective F := h.shifted_injective hg
  let u := LinearEquiv.ofBijective F ⟨i,LinearMap.injective_iff_surjective.mp i⟩
  let T := u.symm.toLinearMap.toContinuousLinearMap
  refine ⟨T-line v,reduced_of_inverse h.idempotent h.killed h.kills ?_ ?_⟩
  · ext1 w
    exact u.symm_apply_apply w
  · ext1 w
    exact u.apply_symm_apply w

theorem resolvent_bound {R : E →L[ℂ] E} (k : Reduced (center H a) (line v) R) :
    ‖R‖ ≤ g⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  by_cases z : R w = 0
  · rw [z,norm_zero]
    positivity
  have p : line v (R w) = 0 := by change (line v * R) w = _; rw [k.pr]; rfl
  have a' : center H a (R w) = w - line v w := by
    change (center H a * R) w = _
    rw [k.ar]
    rfl
  have o : ⟪R w,line v w⟫_ℂ = 0 := by
    rw [line_apply,inner_smul_right,← inner_conj_symm (R w) v,h.perp p,map_zero,mul_zero]
  have e := h.coercive p
  rw [a',inner_sub_right,o,sub_zero] at e
  have b := e.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  rw [← div_eq_inv_mul,le_div_iff₀ hg]
  exact le_of_mul_le_mul_left (by linarith only [b]) (norm_pos_iff.mpr z)

end IsGround
end KSVacuum.Adiabatic
