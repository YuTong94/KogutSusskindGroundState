import KSVacuum.SeventhCost

/-!
# Pair away all terms of total degree seven, uniformly in the dimension
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {J : Type} {r : Finset J} {f : J → I} {v : ℝ}

theorem Potential.seventh (h : Potential L V) (b : v ∈ Set.Icc (0:ℝ) 1)
    (hz : 0 < z) (hu : z ≤ 1)
    (d : ∀ i, ∃ D, Direction i V D ∧ Continuous D) (f : J → I)
    (r : Finset J) (j : ℕ) (m : 2*j+r.card = 7) :
    Remainder z v L V (z^j*expectation z v V (mono r f)) (boundary L r.card) := by
  classical
  induction r using Finset.strongInductionOn generalizing j with
  | _ r ih =>
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < r.card by omega)
    let t := r.erase a
    have u : t.card = r.card-1 := card_erase_of_mem ha
    have e : r.card = t.card+1 := by omega
    have q := erase_ssubset ha
    obtain ⟨D,p,c⟩ := d (f a)
    have g := h.insertion_stop (z:=z) b p c t f (j:=j) (by omega)
    let X := fun l => if f l = f a then expectation z v V (mono (t.erase l) f) else 0
    have w (l) (hl : l ∈ t) : Remainder z v L V (z^(j+1)*X l)
        (boundary L (t.card-1)) := by
      by_cases y : f l = f a
      · rw [show X l = _ from ite_eq_left y,← card_erase_of_mem hl]
        have em : 2*(j+1)+(t.erase l).card = 7 := by
          rw [card_erase_of_mem hl]
          have : 0 < t.card := card_pos.mpr ⟨l,hl⟩
          omega
        exact ih (t.erase l) ((erase_ssubset hl).trans q) (j+1) em
      · rw [show X l = _ from ite_eq_right y,mul_zero]
        exact Remainder.zero.relax (boundary_nonneg h.pos _)
    have l := Remainder.sum w
    rw [← mul_sum,sum_const,nsmul_eq_mul] at l
    have k : mono r f = (fun x => x (f a) * mono t f x) := by
      funext x
      exact (mul_prod_erase r (fun j => x (f j)) ha).symm
    rw [e,boundary,k,h.step b hz hu p c]
    convert g.add l using 1
    unfold X
    ring

end KSVacuum.Perturbed
