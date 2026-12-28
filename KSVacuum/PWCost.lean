import KSVacuum.PWExpansion

/-!
# Bounds on all coefficients, exponents and phases in the expansion
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

namespace Term

abbrev Small (t : Term) (n : ℕ) : Prop := t.coeff ≤ 2^n ∧ t.degree ≤ n ∧ t.rot ≤ 3*n

variable {t u x y : Term} {m n i j k l : ℕ}

theorem Small.mono (h : Small t m) (a : m ≤ n) : Small t n :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) a),h.2.1.trans a,
    h.2.2.trans (Nat.mul_le_mul_left _ a)⟩

theorem Small.times (a : Small t m) (b : Small u n) : Small (t.times u) (m+n) := by
  rw [Small,pow_add]
  refine ⟨Nat.mul_le_mul a.1 b.1,?_,?_⟩
  · have := Nat.add_le_add a.2.1 b.2.1
    simp only [degree,Term.times] at this ⊢
    omega
  · simp only [Term.times,Nat.mul_add]
    exact Nat.add_le_add a.2.2 b.2.2

theorem Small.bar (h : Small t n) : Small t.bar (3*n) :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) (by omega)),h.2.1.trans (by omega),
    Nat.mul_le_mul_left _ h.2.2⟩

theorem Small.power (a : Small t 1) (h : k ≤ n) : Small (t.power k) n := by
  apply Small.mono (m := k) _ h
  refine ⟨Nat.pow_le_pow_left (by simpa using a.1) k,?_,Nat.mul_le_mul_right _
    (by simpa using a.2.2)⟩
  have z := Nat.mul_le_mul_right k a.2.1
  simpa only [degree,Term.power,add_mul,one_mul] using z

theorem Small.scale_choose (a : Small t m) (h : k ≤ n) (j : ℕ) :
    Small (t.scale (k.choose j)) (n+m) := by
  rw [Small,pow_add]
  exact ⟨Nat.mul_le_mul ((Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide) h)) a.1,a.2.1.trans (by omega),
    a.2.2.trans (by omega)⟩

theorem Small.bin (a : Small t 1) (b : Small u 1) (hk : k ≤ n) (hj : j ≤ n) :
    Small (Term.bin t u k j) (3*n) :=
  ((((a.power ((Nat.sub_le _ _).trans hk)).times
    (b.power hj)).scale_choose hk j)).mono (by omega)

theorem Small.choice (a : Small t 1) (b : Small u 1) (c : Small x 1) (d : Small y 1)
    (hk : k ≤ n) (hi : i ≤ n) (hj : j ≤ n) (hl : l ≤ n) :
    Small (Term.choice t u x y k i j l) (7*n) :=
  ((((a.bin b ((Nat.sub_le _ _).trans hk) hj).times
    (c.bin d hi hl)).scale_choose hk i)).mono (by omega)

end Term

theorem raw_small {n : ℕ} (r s : At n) (p : Slots r) :
    (raw r s p).Small (14*n) := by
  have a := Term.Small.choice (t := reTerm) (u := imTerm) (x := negJ) (y := kTerm)
    (by decide) (by decide) (by decide) (by decide) (Nat.sub_le n s.val)
    (by omega : p.1.val ≤ n) (by omega : p.2.1.1.val ≤ n) (by omega : p.2.1.2.val ≤ n)
  have b := Term.Small.choice (t := jTerm) (u := kTerm) (x := reTerm) (y := negI)
    (by decide) (by decide) (by decide) (by decide) (by omega : s.val ≤ n)
    (by omega : r.val-p.1.val ≤ n) (by omega : p.2.2.1.val ≤ n) (by omega : p.2.2.2.val ≤ n)
  exact (a.times b).mono (by omega)

end KSVacuum.Physical.PW
