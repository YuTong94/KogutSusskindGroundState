import KSVacuum.PWDenominator

/-!
# Integer summation with a bound valid at every partial sum
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Quadrature.Hopf

abbrev Digits := ℤ × ℤ

def embedZ : Digits →+ ℂ where
  toFun z := (z.1:ℂ)+(z.2:ℂ)*Complex.I
  map_zero' := by simp
  map_add' := by intro p q; simp; ring

def rotateZ (c : ℕ) : ℕ → Digits
  | 0 => (c,0)
  | k+1 => let p := rotateZ c k; (-p.2,p.1)

theorem rotateZ_eq (c k : ℕ) : embedZ (rotateZ c k) = (c:ℂ) * Complex.I^k := by
  induction k with
  | zero => simp [rotateZ,embedZ]
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← ih,rotateZ]
    simp only [embedZ,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_neg]
    rw [add_mul,mul_assoc,← sq,Complex.I_sq]
    ring

def Term.digits (t : Term) (n : ℕ) := rotateZ (t.numerator n) t.rot

theorem Term.digits_eq {t : Term} {n : ℕ} (h : t.Small n) :
    embedZ (t.digits n) = (factors 4 n:ℂ) * embedQ t.integrate := by
  rw [Term.digits,rotateZ_eq,Term.integrate,quarter_eq,← mul_assoc,← Rat.cast_natCast (α := ℂ),
    Term.numerator_eq h.2.1,Rat.cast_mul,Rat.cast_natCast]

theorem Term.digits_bound {t : Term} {n : ℕ} (h : t.Small n) :
    ‖embedZ (t.digits n)‖ ≤ (2:ℝ)^budget n := by
  rw [Term.digits,rotateZ_eq,norm_mul,norm_pow,Complex.norm_I,one_pow,mul_one,Complex.norm_natCast]
  exact_mod_cast Term.numerator_bound h

namespace Terms

variable {ι : Type} [Fintype ι]

def digits (n : ℕ) (F : ι → Term) := ∑ i, (F i).digits n

theorem digits_eq {n : ℕ} {F : ι → Term} (h : ∀ i, (F i).Small n) :
    embedZ (digits n F) / (factors 4 n:ℂ) = ∫ q, denotation F q ∂probability := by
  rw [← integrate_eq,digits,integrate,map_sum,map_sum]
  simp_rw [Term.digits_eq (h _),← mul_sum]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (factors_pos _ _ (by decide)).ne')]

omit [Fintype ι] in
theorem partial_sum {n : ℕ} {F : ι → Term} (h : ∀ i, (F i).Small n) (s : Finset ι) :
    let z := ∑ i ∈ s, (F i).digits n
    z.1.natAbs ≤ s.card * 2^budget n ∧ z.2.natAbs ≤ s.card * 2^budget n := by
  intro z
  have hN : ‖embedZ z‖ ≤ s.card * (2:ℝ)^budget n := by
    rw [show z = ∑ i ∈ s, (F i).digits n from rfl,map_sum]
    refine (norm_sum_le _ _).trans ?_
    exact (sum_le_sum (fun i _ => Term.digits_bound (h i))).trans_eq
      (by rw [sum_const,nsmul_eq_mul])
  have p := (Complex.abs_re_le_norm (embedZ z)).trans hN
  have q := (Complex.abs_im_le_norm (embedZ z)).trans hN
  simp [embedZ] at p q
  constructor
  · rw [← Int.ofNat_le,Int.natCast_natAbs]
    exact_mod_cast p
  · rw [← Int.ofNat_le,Int.natCast_natAbs]
    exact_mod_cast q

end Terms

end KSVacuum.Physical.PW
