import KSVacuum.PWCost

/-!
# Exact complex rational summation of a finite table of real monomials
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Quadrature.Hopf

abbrev Gaussian := ℚ × ℚ

def embedQ : Gaussian →+ ℂ where
  toFun p := (p.1:ℂ) + (p.2:ℂ)*Complex.I
  map_zero' := by simp
  map_add' := by intro x y; simp; ring

def quarter (c : ℚ) : ℕ → Gaussian
  | 0 => (c,0)
  | k+1 => let p := quarter c k; (-p.2,p.1)

theorem quarter_eq (c : ℚ) (k : ℕ) : embedQ (quarter c k) = (c:ℂ) * Complex.I^k := by
  induction k with
  | zero => simp [quarter,embedQ]
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← ih,quarter]
    simp only [embedQ,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Rat.cast_neg]
    rw [add_mul,mul_assoc,← sq,Complex.I_sq]
    ring

def Term.integrate (t : Term) : Gaussian :=
  quarter (t.coeff * rationalMoment t.first t.second t.third t.fourth) t.rot

theorem Term.integrate_eq (t : Term) :
    embedQ t.integrate = ∫ q, t.val q ∂probability := by
  rw [Term.integrate,quarter_eq,Term.integrated,Rat.cast_mul,Rat.cast_natCast]
  ring

namespace Terms

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def denotation (F : ι → Term) (q : GroupQ) := ∑ i, (F i).val q

@[fun_prop] theorem continuous_denotation (F : ι → Term) : Continuous (denotation F) := by
  unfold denotation
  fun_prop

def integrate (F : ι → Term) : Gaussian := ∑ i, (F i).integrate

theorem integrate_eq (F : ι → Term) :
    embedQ (integrate F) = ∫ q, denotation F q ∂probability := by
  rw [integrate,map_sum]
  simp only [Term.integrate_eq,denotation]
  rw [integral_finsetSum _ (fun i _ => int_compact (Term.continuous_val _))]

def product (F : ι → Term) (G : κ → Term) (i : ι × κ) := (F i.1).times (G i.2)

def starTable (F : ι → Term) (i : ι) := (F i).bar

theorem product_eval (F : ι → Term) (G : κ → Term) (q : GroupQ) :
    denotation (product F G) q = denotation F q * denotation G q := by
  simp only [denotation,product,Fintype.sum_prod_type,Term.times_val,← mul_sum,← sum_mul]

theorem star_eval (F : ι → Term) (q : GroupQ) :
    denotation (starTable F) q = conj (denotation F q) := by
  simp only [denotation,starTable,Term.bar_val,map_sum]

theorem one_eval (t : Term) (q : GroupQ) :
    denotation (fun _ : Unit => t) q = t.val q := by simp [denotation]

end Terms

end KSVacuum.Physical.PW
