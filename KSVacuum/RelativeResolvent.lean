import KSVacuum.ReducedInverse
import Mathlib.Tactic.Ring

/-!
# The reduced inverse under a relative derivative

For a centered operator A, use A′ = rA + V − sI. The term rA
disappears from the projection derivative and contributes just −rR
to the derivative of the reduced inverse.
-/

noncomputable section
namespace KSVacuum.Adiabatic

variable {B : Type*} [NormedRing B] {A P R V F : B} {L M b : ℝ}

theorem prod_bound {U W : B} {u w : ℝ} (hu : ‖U‖ ≤ u) (hw : ‖W‖ ≤ w) :
    ‖U*W‖ ≤ u*w :=
  (norm_mul_le _ _).trans (mul_le_mul hu hw (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem dProj_bound (hp : ‖P‖ ≤ 1) (hr : ‖R‖ ≤ L) (hv : ‖V‖ ≤ M) :
    ‖dProj P R V‖ ≤ 2*M*L := by
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  exact (add_le_add (prod_bound (prod_bound hr hv) hp)
    (prod_bound (prod_bound hp hv) hr)).trans_eq (by ring)

theorem Y_bound (hp : ‖P‖ ≤ 1) (hr : ‖R‖ ≤ L) (hv : ‖V‖ ≤ M) :
    ‖Y P R V‖ ≤ 2*M*L^2 := by
  apply (norm_sub_le _ _).trans
  exact (add_le_add (prod_bound (prod_bound (prod_bound hp hv) hr) hr)
    (prod_bound (prod_bound (prod_bound hr hr) hv) hp)).trans_eq (by ring)

variable [NormedAlgebra ℝ B] {r s : ℝ}

def relative (A V : B) (r s : ℝ) := r • A + V - s • (1:B)

theorem Reduced.cancel (h : Reduced A P R) (V : B) (r s : ℝ) :
    dProj P R (relative A V r s) = dProj P R V := by
  simp only [dProj,relative,mul_sub,mul_add,sub_mul,add_mul,mul_smul_comm,
    smul_mul_assoc,mul_one,mul_assoc,h.ap,h.ar,h.pr,h.rp,mul_zero,smul_zero,
    sub_zero,zero_add,h.pp]
  rw [sub_self,smul_zero,zero_add]

theorem Reduced.sandwich (h : Reduced A P R) (V : B) (r s : ℝ) :
    R * relative A V r s * R = r • R + R*V*R - s • (R*R) := by
  rw [relative,mul_sub,mul_add,mul_smul_comm,mul_smul_comm,mul_one,sub_mul,
    add_mul,smul_mul_assoc,smul_mul_assoc,h.rar]

theorem Reduced.inverse_bound (h : Reduced A P R) (hp : ‖P‖ ≤ 1)
    (hr : ‖R‖ ≤ L) (hv : ‖V‖ ≤ M) (hb : ‖r‖ ≤ b) (hs : ‖s‖ ≤ M)
    (hf : F = -(R * relative A V r s * R) - R * dProj P R V - dProj P R V * R) :
    ‖F‖ ≤ b*L + 6*M*L^2 := by
  have hm := (norm_nonneg _).trans hv
  have hc := (norm_nonneg _).trans hb
  have k := dProj_bound hp hr hv
  have p : ‖r • R‖ ≤ b*L :=
    (norm_smul_le _ _).trans (mul_le_mul hb hr (norm_nonneg _) hc)
  have q : ‖s • (R*R)‖ ≤ M*(L*L) :=
    (norm_smul_le _ _).trans (mul_le_mul hs (prod_bound hr hr) (norm_nonneg _) hm)
  have e : ‖-(r • R + R*V*R - s • (R*R))‖ ≤ b*L + L*M*L + M*(L*L) := by
    rw [norm_neg]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add p (prod_bound (prod_bound hr hv) hr))) q)
  rw [hf,h.sandwich]
  apply (norm_sub_le _ _).trans
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add e
    (prod_bound hr k))) (prod_bound k hr)).trans_eq (by ring)

end KSVacuum.Adiabatic
