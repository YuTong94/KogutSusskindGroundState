import KSVacuum.FourierChord
import KSVacuum.EnergyTest

/-!
# Exact normalization of the finite Fourier readout

No independence of successive time points is assumed. Cross terms
cancel by orthogonality of the discrete Fourier modes.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace KSVacuum.Measurement.Fourier

variable {M : ℕ}

def offset (x : ℝ) (j : Fin M) := x - (j.val:ℝ)/M
def mode (x : ℝ) (j i : Fin M) := turn (i.val*offset x j)
def packet (x : ℝ) (j : Fin M) := ∑ i : Fin M, mode x j i
def amplitude (x : ℝ) (j : Fin M) := packet x j / M

theorem cancellation (i k : Fin M) (h : i ≠ k) :
    ∑ j : Fin M, turn (j.val * ((k.val - (i.val:ℝ))/M)) = 0 := by
  have l : 0 < (M:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have a : (i.val:ℝ) < M := by exact_mod_cast i.isLt
  have b : (k.val:ℝ) < M := by exact_mod_cast k.isLt
  have p : (k.val:ℝ) ≠ i.val := by exact_mod_cast (Fin.val_ne_of_ne h.symm)
  have v : |(k.val - (i.val:ℝ))/M| < 1 := by
    rw [abs_div,abs_of_pos l,div_lt_iff₀ l,one_mul,abs_lt]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.val,Nat.cast_nonneg (α := ℝ) i.val]
  have n := turn_ne_one (div_ne_zero (sub_ne_zero.mpr p) l.ne') v
  have e := geometric M ((k.val-(i.val:ℝ))/M)
  rw [mul_div_cancel₀ _ l.ne',sub_eq_add_neg,turn_add,turn_neg,
    turn_integer,turn_integer,map_one,one_mul,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr n)

theorem orthogonal (x : ℝ) (i k : Fin M) :
    ∑ j : Fin M, mode x j i * conj (mode x j k) = if i = k then (M:ℂ) else 0 := by
  by_cases h : i = k
  · subst k
    simp [mode,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_turn]
  rw [ite_eq_right h]
  have e (j : Fin M) : mode x j i * conj (mode x j k) =
      turn ((i.val-(k.val:ℝ))*x) * turn (j.val * ((k.val - (i.val:ℝ))/M)) := by
    rw [mode,mode,← turn_neg,← turn_add,← turn_add,offset]
    congr 1
    ring
  simp_rw [e,← mul_sum,cancellation i k h,mul_zero]

theorem packet_mass (M : ℕ) (x : ℝ) : ∑ j : Fin M, ‖packet x j‖^2 = (M:ℝ)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast]
  simp_rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,packet,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _i : Fin M, (M:ℂ) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp [orthogonal]
    _ = _ := by simp [sq]

theorem amplitude_mass (hm : 0 < M) (x : ℝ) : ∑ j : Fin M, ‖amplitude x j‖^2 = 1 := by
  simp only [amplitude,norm_div,Complex.norm_natCast,div_pow]
  rw [← sum_div,packet_mass,div_self (by positivity)]

end KSVacuum.Measurement.Fourier
