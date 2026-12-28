import KSVacuum.PWKernel
import KSVacuum.PWSpinors

/-!
# Gram identities for arbitrary complex spinor parameters
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

variable {m n : ℕ}

def bracket (f g : GroupQ → ℂ) := ∫ q, conj (f q) * g q ∂probability

theorem change_var (l r : GroupQ) (f : GroupQ → ℂ) :
    (∫ q, f q ∂probability) = ∫ q, f (l*(q*r)) ∂probability :=
  ((integral_mul_right_eq_self (μ := probability) (fun q => f (l*q)) r).trans
    (integral_mul_left_eq_self _ _)).symm

theorem two_sided (h : m ≤ n) (a b c d : GroupQ) :
    (∫ q, conj (A (a*(q*b)))^n * A (c*(q*d))^m ∂probability) =
      if n = m then (A (c*a⁻¹)*A (b⁻¹*d))^n/((n:ℂ)+1) else 0 := by
  rw [change_var a⁻¹ b⁻¹]
  have f (q : GroupQ) : a*(a⁻¹*(q*b⁻¹)*b) = q := by group
  have g (q : GroupQ) : c*(a⁻¹*(q*b⁻¹)*d) = c*a⁻¹*(q*(b⁻¹*d)) := by group
  simp_rw [f,g]
  exact kernel h _ _

def coherent (n : ℕ) (z t : ℂ) (q : GroupQ) := (entry z t q)^n

@[fun_prop] theorem continuous_coherent (n : ℕ) (z t : ℂ) : Continuous (coherent n z t) :=
  (continuous_entry _ _).pow _

def normal (z t : ℂ) (n : ℕ) := ((scale z : ℂ) * scale t)^n

theorem normal_ne (z t : ℂ) (n : ℕ) : normal z t n ≠ 0 := by
  unfold normal
  exact pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos _).ne')
    (Complex.ofReal_ne_zero.mpr (scale_pos _).ne'))

theorem paired (h : m ≤ n) (z t w u : ℂ) :
    normal z t n * normal w u m * bracket (coherent n z t) (coherent m w u) =
    if n = m then ((scale w * scale z * (1+conj z*w)) *
      (scale t * scale u * (1+conj t*u)))^n/((n:ℂ)+1) else 0 := by
  have e := two_sided h (left z) (right t) (left w) (right u)
  rw [left_pair,right_pair] at e
  apply Eq.trans _ e
  rw [bracket,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [normal,coherent,generate,map_pow,map_mul,Complex.conj_ofReal,mul_pow]
  ring

theorem gram (n : ℕ) (z t w u : ℂ) :
    bracket (coherent n z t) (coherent n w u) =
      (1+conj z*w)^n*(1+conj t*u)^n / ((n:ℂ)+1) := by
  apply mul_left_cancel₀ (mul_ne_zero (normal_ne z t n) (normal_ne w u n))
  rw [paired (le_refl _),ite_eq_left rfl,normal,normal]
  simp only [mul_pow]
  ring

theorem different (h : m < n) (z t w u : ℂ) :
    bracket (coherent n z t) (coherent m w u) = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero (normal_ne z t n) (normal_ne w u m))
  rw [paired h.le,ite_eq_right h.ne',mul_zero]

end KSVacuum.Physical.PW
