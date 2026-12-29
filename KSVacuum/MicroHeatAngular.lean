import KSVacuum.PWFreeKernel

/-!
# The spin character as a continuous function of the class angle
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

def phase (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

def spinSum (z : ℂ) (n : ℕ) := ∑ i ∈ range (n+1), conj z ^ i * z ^ (n-i)

def angular (θ : ℝ) (n : ℕ) := (spinSum (phase θ) n).re

theorem phase_norm (θ : ℝ) : ‖phase θ‖ = 1 := by
  simp [phase,Complex.norm_exp]

theorem phase_pow (θ : ℝ) (n : ℕ) : phase θ ^ n = phase (n*θ) := by
  rw [phase,phase,← Complex.exp_natCast_mul]
  push_cast
  ring_nf

theorem phase_re (θ : ℝ) : (phase θ).re = cos θ := by
  simp [phase,Complex.exp_re]

theorem phase_im (θ : ℝ) : (phase θ).im = sin θ :=
  Complex.exp_ofReal_mul_I_im θ

theorem spinSum_conj (z : ℂ) (n : ℕ) : spinSum (conj z) n = conj (spinSum z n) := by
  simp only [spinSum,map_sum,map_mul,map_pow]

theorem spinSum_identity (z : ℂ) (n : ℕ) :
    (z-conj z)*spinSum z n = z^(n+1) - conj z^(n+1) := by
  simpa only [spinSum,Nat.add_sub_cancel] using
    (Commute.all (conj z) z).mul_neg_geom_sum₂ (n+1)

theorem angular_sin (θ : ℝ) (n : ℕ) :
    sin θ * angular θ n = sin (((n:ℝ)+1) * θ) := by
  have e := congrArg Complex.im (spinSum_identity (phase θ) n)
  rw [← map_pow,phase_pow] at e
  simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    phase_im,phase_re,Nat.cast_add,Nat.cast_one] at e
  unfold angular
  linarith

theorem angular_bound (θ : ℝ) (n : ℕ) : |angular θ n| ≤ n+1 := by
  apply (Complex.abs_re_le_norm _).trans
  unfold spinSum
  apply (norm_sum_le _ _).trans
  simp [norm_pow,phase_norm]

@[fun_prop] theorem angular_continuous (n : ℕ) : Continuous (fun θ => angular θ n) := by
  unfold angular spinSum phase
  fun_prop

end KSVacuum.Physical.PW.Micro
