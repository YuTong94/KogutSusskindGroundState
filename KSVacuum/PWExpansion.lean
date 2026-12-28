import KSVacuum.PWBinomial
import KSVacuum.PWNormalized

/-!
# Computable integer coefficients in the real-coordinate expansion
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Quadrature.Hopf
variable {n : ℕ}
open Term

def reTerm : Term := ⟨1,0,1,0,0,0⟩
def imTerm : Term := ⟨1,1,0,1,0,0⟩
def jTerm : Term := ⟨1,0,0,0,1,0⟩
def kTerm : Term := ⟨1,1,0,0,0,1⟩
def negJ : Term := ⟨1,2,0,0,1,0⟩
def negI : Term := ⟨1,3,0,1,0,0⟩

theorem atoms (q : GroupQ) :
    reTerm.val q + imTerm.val q = A q ∧
    negJ.val q + kTerm.val q = -conj (B q) ∧
    jTerm.val q + kTerm.val q = B q ∧
    reTerm.val q + negI.val q = conj (A q) := by
  have h : Complex.I^3 = -Complex.I := by
    rw [show 3 = 2+1 by decide,pow_succ,Complex.I_sq,neg_one_mul]
  simp [reTerm,imTerm,jTerm,kTerm,negJ,negI,Term.val,h,Complex.I_sq]
  constructor
  · apply Complex.ext <;> simp [A]
  constructor
  · apply Complex.ext <;> simp [B]
  constructor
  · apply Complex.ext <;> simp [B]
  · apply Complex.ext <;> simp [A]

abbrev PairIndex (n : ℕ) := At n × At n
abbrev Slots (r : At n) := At r.val × PairIndex n × PairIndex n

def raw (r s : At n) (p : Slots r) : Term :=
  (choice reTerm imTerm negJ kTerm (n-s.val) p.1.val p.2.1.1.val p.2.1.2.val).times
    (choice jTerm kTerm reTerm negI s.val (r.val-p.1.val) p.2.2.1.val p.2.2.2.val)

theorem raw_size (r : At n) : Fintype.card (Slots r) ≤ (n+1)^5 := by
  simp only [Slots,PairIndex,At,Fintype.card_prod,Fintype.card_fin]
  apply (Nat.mul_le_mul_right _ (show r.val+1 ≤ n+1 from r.isLt)).trans_eq
  ring

theorem raw_sum (r s : At n) (q : GroupQ) :
    (∑ p : Slots r, (raw r s p).val q) = (occupation s q).coeff r.val := by
  obtain ⟨e,f,g,h⟩ := atoms q
  rw [occupation,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (form (A q) (-conj (B q)) ^ (n-s.val)).coeff i *
      (form (B q) (conj (A q)) ^ s.val).coeff j),
    ← Fin.sum_univ_eq_sum_range,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  have hi : i.val ≤ n := by omega
  have hs : s.val ≤ n := by omega
  have hri : r.val-i.val ≤ n := by omega
  simp only [raw,times_val,← mul_sum,← sum_mul,
    choice_val (Nat.sub_le n s.val) hi,choice_val hs hri,e,f,g,h]

def normalize (r s : At n) := Real.sqrt (((n:ℝ)+1)*n.choose s.val/n.choose r.val)

theorem psi_expansion (r s : At n) (q : GroupQ) :
    psi r s q = (normalize r s:ℂ) * ∑ p : Slots r, (raw r s p).val q := by
  rw [formula,raw_sum]; rfl

end KSVacuum.Physical.PW
