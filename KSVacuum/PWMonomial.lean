import KSVacuum.PWMembership

/-!
# Reducing the fourth power using the equation of the unit sphere
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor Test Quadrature
variable {m n : ℕ} {f g : GroupQ → ℂ}
open Module

def mono (a b c d : ℕ) : Functions₁ :=
  letter (frame4 0) ^ a * letter (frame4 1) ^ b * letter (frame4 2) ^ c * letter (frame4 3) ^ d

theorem power_eq (d : Fin 4 → ℕ) : power d = mono (d 0) (d 1) (d 2) (d 3) := by
  rw [power,Fin.prod_univ_four,mono]

theorem sphere : (letter (frame4 0))^2 + (letter (frame4 1))^2 +
    (letter (frame4 2))^2 + (letter (frame4 3))^2 = (1:Functions₁) := by
  ext1 q
  simp only [add_apply,pow_apply,one_apply,
    coordinate0,coordinate1,coordinate2,coordinate3]
  exact_mod_cast Hopf.sum_sq q

theorem reduce (a b c d : ℕ) :
    mono a b c (d+2) =
      mono a b c d - mono (a+2) b c d - mono a (b+2) c d - mono a b (c+2) d := by
  have e : letter (frame4 3)^2 =
      1 - letter (frame4 0)^2 - letter (frame4 1)^2 - letter (frame4 2)^2 := by
    nth_rw 1 [← sphere]
    abel
  simp only [mono,pow_add,e]
  ring

abbrev Label (n : ℕ) := Σ q : At n, At q.val × At q.val

def standard (x : Label n) : Functions₁ :=
  let q := x.1.val
  let r := x.2.1.val
  let s := x.2.2.val
  if r+s ≤ q then mono r s (q-r-s) 0
  else mono (q-r) (q-s) (r+s-q-1) 1

def reduced (n : ℕ) := Submodule.span ℂ (Set.range (standard (n := n)))

theorem reduced_zero {a b c : ℕ} (h : a+b+c ≤ n) : mono a b c 0 ∈ reduced n := by
  let q : At n := ⟨a+b+c,by omega⟩
  let x : Label n := ⟨q,⟨a,show a < a+b+c+1 by omega⟩,⟨b,show b < a+b+c+1 by omega⟩⟩
  refine Submodule.subset_span (Set.mem_range.mpr ⟨x,?_⟩)
  simp only [standard,x,q]
  rw [ite_eq_left (by omega),show a+b+c-a-b=c by omega]

theorem reduced_one {a b c : ℕ} (h : a+b+c+1 ≤ n) : mono a b c 1 ∈ reduced n := by
  let q : At n := ⟨a+b+c+1,by omega⟩
  let x : Label n := ⟨q,⟨q.val-a,by omega⟩,⟨q.val-b,by omega⟩⟩
  refine Submodule.subset_span (Set.mem_range.mpr ⟨x,?_⟩)
  have ha : q.val = a+b+c+1 := rfl
  simp only [standard,x]
  rw [ite_eq_right (by omega),show q.val-(q.val-a)=a by omega,show q.val-(q.val-b)=b by omega,
    show q.val-a+(q.val-b)-q.val-1=c by omega]

theorem reduced_mem {a b c d : ℕ} (h : a+b+c+d ≤ n) : mono a b c d ∈ reduced n := by
  induction d using Nat.strong_induction_on generalizing a b c with
  | ind d ih =>
    match d with
    | 0 => exact reduced_zero h
    | 1 => exact reduced_one h
    | d+2 =>
      rw [reduce]
      exact (reduced n).sub_mem ((reduced n).sub_mem ((reduced n).sub_mem
        (ih d (by omega) (by omega)) (ih d (by omega) (by omega)))
        (ih d (by omega) (by omega))) (ih d (by omega) (by omega))

theorem contained (n : ℕ) : polys n ≤ reduced n := by
  apply Submodule.span_le.mpr
  rintro f ⟨d,hd,rfl⟩
  rw [power_eq]
  rw [Fin.sum_univ_four] at hd
  exact reduced_mem hd

theorem rank_upper (n : ℕ) : finrank ℂ (subspace n) ≤ Fintype.card (Label n) := by
  classical
  let _ : FiniteDimensional ℂ (reduced n) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  apply (Submodule.finrank_map_le _ _).trans
  apply (Submodule.finrank_mono (contained n)).trans
  apply (finrank_span_le_card _).trans
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem label_count (n : ℕ) : Fintype.card (Label n) = ∑ q ∈ range (n+1), (q+1)^2 := by
  unfold Label
  rw [Fintype.card_sigma,← Fin.sum_univ_eq_sum_range]
  simp [At,sq]

end KSVacuum.Physical.PW
