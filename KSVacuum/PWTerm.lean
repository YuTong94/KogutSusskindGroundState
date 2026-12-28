import KSVacuum.PWRational

/-!
# Exact monomial arithmetic for one-link matrix entries
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Quadrature.Hopf

/-- A natural coefficient times a power of the imaginary unit and a real monomial. -/
structure Term where
  coeff : ℕ
  rot : ℕ
  first : ℕ
  second : ℕ
  third : ℕ
  fourth : ℕ
  deriving Repr, DecidableEq

namespace Term

def degree (t : Term) := t.first + t.second + t.third + t.fourth

def val (t : Term) (q : GroupQ) : ℂ :=
  (t.coeff:ℂ)*Complex.I^t.rot *
    ((a q^t.first * b q^t.second * c q^t.third * d q^t.fourth : ℝ) : ℂ)

@[fun_prop] theorem continuous_val (t : Term) : Continuous t.val := by
  unfold val
  fun_prop

def scale (k : ℕ) (t : Term) : Term := { t with coeff := k*t.coeff }

def times (t u : Term) : Term := ⟨t.coeff*u.coeff,t.rot+u.rot,t.first+u.first,
  t.second+u.second,t.third+u.third,t.fourth+u.fourth⟩

def power (t : Term) (k : ℕ) : Term := ⟨t.coeff^k,t.rot*k,t.first*k,t.second*k,t.third*k,t.fourth*k⟩

def bar (t : Term) : Term := { t with rot := 3*t.rot }

theorem scale_val (k : ℕ) (t : Term) (q : GroupQ) :
    (t.scale k).val q = k * t.val q := by
  simp only [val,scale,Nat.cast_mul,mul_assoc]

theorem times_val (t u : Term) (q : GroupQ) :
    (t.times u).val q = t.val q * u.val q := by
  simp only [times,val,pow_add,Nat.cast_mul,Complex.ofReal_mul]
  ring

theorem power_val (t : Term) (k : ℕ) (q : GroupQ) :
    (t.power k).val q = t.val q ^ k := by
  simp only [power,val,Nat.cast_pow,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow,← pow_mul]

theorem bar_val (t : Term) (q : GroupQ) : t.bar.val q = conj (t.val q) := by
  have h : Complex.I^3 = -Complex.I := by
    rw [show 3 = 2+1 by decide,pow_succ,Complex.I_sq,neg_one_mul]
  simp only [bar,val,map_mul,map_natCast,map_pow,Complex.conj_ofReal,Complex.conj_I,pow_mul,h]

theorem integrated (t : Term) :
    (∫ q, t.val q ∂probability) = (t.coeff:ℂ)*Complex.I^t.rot *
      (rationalMoment t.first t.second t.third t.fourth:ℂ) := by
  rw [← Complex.ofReal_ratCast,rationalMoment_spec,moment,← integral_complex_ofReal]
  unfold val
  rw [integral_const_mul]

end Term

end KSVacuum.Physical.PW
