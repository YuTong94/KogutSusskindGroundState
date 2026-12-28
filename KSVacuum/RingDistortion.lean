import KSVacuum.Retention

/-!
# Cancellation of the ground energy when normalizing a ring
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open scoped InnerProductSpace
namespace KSVacuum.Transfer

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

open Set Real

namespace Rows

structure Distortion (r k : Rows μ) (Q R D : ℝ) where
  a : ℝ
  b : ℝ
  pos : 0 < a
  pos' : 0 < b
  down : r.Below k a
  up : k.Below r b
  cost : exp (-D) ≤ a^2 * b^2
  mass : r.joint univ univ = Q
  mass' : k.joint univ univ = R
  total : 0 < Q
  total' : 0 < R

namespace Distortion
variable {r k : Rows μ} {Q R D : ℝ} (h : Distortion r k Q R D)

def flip : Distortion k r R Q D :=
  ⟨h.b,h.a,h.pos',h.pos,h.up,h.down,h.cost.trans_eq (mul_comm _ _),
    h.mass',h.mass,h.total',h.total⟩

theorem scale {x y : ℝ} (hx : 0 ≤ x) (hy : h.a^2*x ≤ y) :
    exp (-D) * (x/Q) ≤ y/R := by
  have e : h.b^2 * R ≤ Q := by
    simpa only [h.mass,h.mass'] using h.up.joint_le h.pos'.le univ MeasurableSet.univ
  rw [← mul_div_assoc,div_le_div_iff₀ h.total h.total']
  calc
    _ ≤ h.a^2*h.b^2*x*R := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.cost hx)
      h.total'.le
    _ = (h.a^2*x)*(h.b^2*R) := by ring
    _ ≤ _ := mul_le_mul hy e (mul_nonneg (sq_nonneg _) h.total'.le)
      ((mul_nonneg (sq_nonneg _) hx).trans hy)

include h in
theorem joint (A : Set Ω) {B : Set Ω} (hb : MeasurableSet B) :
    exp (-D) * (r.joint A B/Q) ≤ k.joint A B/R :=
  h.scale (joint_nn _ _ _) (h.down.joint_le h.pos.le A hb)

theorem reverse {x y : ℝ} (hy : 0 ≤ y) (hx : h.b^2*y ≤ x) :
    y/R ≤ exp D * (x/Q) := by
  have t := h.flip.scale hy hx
  rwa [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at t

include h in
theorem marginal {u : Retention Ω} (hr : u.Acts r) (hk : u.Acts k) (A : Set Ω) :
    k.marginal A/R ≤ exp D * (r.marginal A/Q) :=
  h.reverse (k.marginal_nonneg _) (u.marginal_le hk hr h.up h.pos'.le A)

include h in
theorem failure {u : Retention Ω} (hr : u.Acts r) (hk : u.Acts k)
    {δ : ℝ} (hz : r.failureMass ≤ Q * (exp (-D)*δ)) : k.failureMass ≤ R*δ := by
  have n := (sq_nonneg _).trans k.hs_bound
  have t := (h.reverse n (u.failure_le hk hr h.up h.pos'.le)).trans
    (mul_le_mul_of_nonneg_left ((div_le_iff₀' h.total).mpr hz) (exp_pos _).le)
  rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] at t
  exact (div_le_iff₀' h.total').mp t

end Distortion
end Rows
end KSVacuum.Transfer
