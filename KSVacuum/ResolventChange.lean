import KSVacuum.RelativeResolvent

/-!
# Two-point identities for the ground projection and reduced inverse

They give Lipschitz control in the centered Hamiltonian using only
the norms of the projections and inverse gaps at the two endpoints.
-/

noncomputable section
namespace KSVacuum.Adiabatic.Reduced

section Algebra
variable {B : Type*} [Ring B] {A P R C Q S : B}
  (h : Reduced A P R) (k : Reduced C Q S)
include h k

theorem change_projection : Q-P = -(R*(C-A)*Q) - P*(C-A)*S := by
  rw [mul_sub,mul_sub,sub_mul,sub_mul,mul_assoc R C Q,k.ap,mul_zero,h.ra,
    sub_mul,h.pa,zero_mul,mul_assoc P C S,k.ar,mul_sub,one_mul,mul_one]
  abel

theorem change_inverse : S-R = -(R*(C-A)*S) - (Q-P)*S - R*(Q-P) := by
  rw [mul_sub,sub_mul,mul_assoc R C S,k.ar,h.ra,mul_sub,sub_mul,one_mul,mul_one,
    sub_mul,k.pr,mul_sub,h.rp]
  abel

end Algebra

variable {B : Type*} [NormedRing B] {A P R C Q S : B} {L : ℝ}
  (h : Reduced A P R) (k : Reduced C Q S)
include h k

theorem projection_lipschitz (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1)
    (hr : ‖R‖ ≤ L) (hs : ‖S‖ ≤ L) :
    ‖Q-P‖ ≤ (2*L)*‖C-A‖ := by
  rw [h.change_projection k]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  exact (add_le_add (prod_bound (prod_bound hr le_rfl) hq)
    (prod_bound (prod_bound hp le_rfl) hs)).trans_eq (by ring)

theorem inverse_lipschitz (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1)
    (hr : ‖R‖ ≤ L) (hs : ‖S‖ ≤ L) :
    ‖S-R‖ ≤ (5*L^2)*‖C-A‖ := by
  have d := h.projection_lipschitz k hp hq hr hs
  rw [h.change_inverse k]
  have e : ‖-(R*(C-A)*S)‖ ≤ L*‖C-A‖*L := by
    rw [norm_neg]
    exact prod_bound (prod_bound hr le_rfl) hs
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add e (prod_bound d hs)))
    (prod_bound hr d)).trans_eq (by ring))

end KSVacuum.Adiabatic.Reduced
