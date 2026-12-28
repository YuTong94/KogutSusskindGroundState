import KSVacuum.HessianAverage

/-!
# The resolvent identity in the exponential norm
-/

noncomputable section
open Finset Real intervalIntegral
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]
open _root_.Unitary
variable {s : H.IsHermitian} {f g : ℝ → ℝ}
open scoped MatrixOrder
variable {A : ℝ → Mat I}

omit [DecidableEq I] in
theorem Grid.Bound.mono (h : G.Bound α M H) (e : M ≤ L) : G.Bound α L H :=
  ⟨fun i => (h.1 i).trans e,fun i => (h.2 i).trans e⟩

omit [DecidableEq I] in
theorem Grid.Bound.reverse (h : G.Bound α M (H-K)) : G.Bound α M (K-H) := by
  have e {H K : Mat I} (l : G.Rows α M (H-K)) : G.Rows α M (K-H) := by
    intro i
    simpa only [Matrix.sub_apply,abs_sub_comm (K i _)] using l i
  refine ⟨e h.1,?_⟩
  rw [transpose_sub]
  apply e
  rw [← transpose_sub]
  exact h.2

theorem resolvent_identity (u : IsUnit H.det) (v : IsUnit K.det) :
    H⁻¹ - K⁻¹ = H⁻¹ * (K-H) * K⁻¹ := by
  rw [Matrix.mul_sub,Matrix.sub_mul,nonsing_inv_mul H u,Matrix.mul_assoc,
    mul_nonsing_inv K v,mul_one,one_mul]

theorem Localized.pencil_bound (h : Localized G α c M H)
    (v : G.Growth V k) (hv : 0 ≤ V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 1 ≤ a+b) :
    G.Bound (decay α c M/2) (bill V α c M k) (pencil H a b)⁻¹ :=
  v.bound hv h.range.1 (div_nonneg (by norm_num) (margin_pos h.gap).le) (h.uniform_entry ha hb hl)

theorem pencil_difference (h : Localized G α c M H) (l : Localized G α c M K)
    (v : G.Growth V k) (hv : 0 ≤ V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 1 ≤ a+b) (h' : a ≤ 1)
    (he : 0 ≤ η) (r : η ≤ decay α c M/2) (hL : 0 ≤ L) (d : G.Bound η L (H-K)) :
    G.Bound η ((bill V α c M k)^2 * L) ((pencil H a b)⁻¹ - (pencil K a b)⁻¹) := by
  have q := (margin_pos h.gap).trans_le (denominator h.gap ha hb hl)
  rw [resolvent_identity (unit (pencil_lower h.positive ha b) q)
    (unit (pencil_lower l.positive ha b) q)]
  have e : pencil K a b - pencil H a b = a • (K-H) := by
    rw [pencil,pencil,add_sub_add_right_eq_sub,smul_sub]
  have t := h.bill_nonneg hv k
  rw [e,show bill V α c M k ^ 2 * L = bill V α c M k * L * bill V α c M k by ring]
  have w := (d.reverse.smul ha).mono (mul_le_of_le_one_left hL h')
  exact (((h.pencil_bound v hv ha hb hl).lower r).mul w he t hL).mul
    ((l.pencil_bound v hv ha hb hl).lower r) he (mul_nonneg t hL) t

end KSVacuum.Hessian
