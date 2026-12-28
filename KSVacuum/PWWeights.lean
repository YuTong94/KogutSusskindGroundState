import KSVacuum.PWDiagonal

/-!
# Diagonal characters and their variation in chordal distance
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

variable {n : ℕ}
open Polynomial

def character (s : At n) (z : GroupQ) := (A z)^(n-s.val) * conj (A z)^s.val

theorem diag_spin (z : GroupQ) (h : B z = 0) (r s : At n) :
    spin z r s = if r = s then character s z else 0 := by
  have e : occupation s z = C (character s z) * X^s.val := by
    simp only [occupation,form,h,map_zero,neg_zero,zero_mul,add_zero,zero_add,
      character,map_mul,map_pow,mul_pow,mul_assoc]
  rw [spin,element,e,coeff_C_mul_X_pow]
  simp only [Fin.val_inj]
  split
  · subst r
    rw [← sq,weight_sq,← mul_assoc,inv_mul_cancel₀ (choose_ne s),one_mul]
  · rw [mul_zero,mul_zero]

theorem near_one {z w : ℂ} (hz : ‖z‖ = 1) :
    ‖z*w-1‖ ≤ ‖z-1‖+‖w-1‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ z _).trans
  rw [← mul_sub_one,norm_mul,hz,one_mul,add_comm]

theorem near_pow {z : ℂ} (hz : ‖z‖ = 1) (j : ℕ) :
    ‖z^j-1‖ ≤ j * ‖z-1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Nat.cast_succ,add_mul,one_mul,add_comm (_ * ‖z-1‖)]
    exact (near_one hz).trans (add_le_add le_rfl ih)

theorem character_bound (z : GroupQ) (h : B z = 0) (s : At n) :
    ‖character s z-1‖ ≤ n*‖reprQ z - 1‖ := by
  have hz : ‖A z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    have hb := norm_B z
    rw [h,norm_zero] at hb
    rw [norm_A]
    linarith
  have hc : ‖conj (A z)‖ = 1 := by rw [Complex.norm_conj,hz]
  rw [character]
  apply (near_one (by rw [norm_pow,hz,one_pow])).trans
  apply (add_le_add (near_pow hz _) (near_pow hc _)).trans_eq
  rw [show conj (A z) - 1 = conj (A z - 1) by rw [map_sub,map_one],Complex.norm_conj,
    ← add_mul,← Nat.cast_add,Nat.sub_add_cancel (Nat.le_of_lt_succ s.isLt),diag_distance z h]

end KSVacuum.Physical.PW
