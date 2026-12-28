import KSVacuum.PairingRemainder

/-!
# A finite recursion for the cost of the odd boundary terms
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {J : Type} {r : Finset J} {f : J → I} {v : ℝ}

def boundary (L : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => L*coefficient L n + n*boundary L (n-1)

theorem boundary_nonneg (h : 0 ≤ L) (n : ℕ) : 0 ≤ boundary L n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [boundary]
    | succ n =>
      rw [boundary]
      have := ih (n-1) (by omega)
      unfold coefficient
      positivity

omit [DecidableEq I] in
theorem Remainder.factors (r : Finset J) (f : J → I) {D : (I → ℝ) → ℝ}
    {j : ℕ} {B : ℝ} (c : Continuous D) (p : ∀ x, |D x| ≤ B) (e : 8 ≤ 2*j+r.card) :
    Remainder z v L V (z^j*expectation z v V (fun x => mono r f x * D x))
      (B*coefficient L r.card) := by
  classical
  let E := (Fintype.equivFinOfCardEq (Fintype.card_coe r)).symm
  let g := fun i => f (E i)
  have m : mono univ g = mono r f := by
    funext x
    have b := E.prod_comp (fun j => x (f j))
    exact b.trans (prod_attach r (fun j => x (f j)))
  rw [← m]
  exact Remainder.single g D B c p e

theorem Potential.insertion_stop (h : Potential L V) (b : v ∈ Set.Icc (0:ℝ) 1)
    {D : (I → ℝ) → ℝ} (d : Direction i V D) (c : Continuous D)
    (r : Finset J) (f : J → I) {j : ℕ} (k : 8 ≤ 2*(j+1)+r.card) :
    Remainder z v L V
      (-v*(z^(j+1)*expectation z v V (fun x => mono r f x * D x)))
      (L*coefficient L r.card) := by
  have m := Remainder.factors (z:=z) (v:=v) (V:=V) (L:=L) r f c (h.derivative d) k
  have o : 0 ≤ coefficient L r.card := by unfold coefficient; positivity
  exact (m.scale (-v)).relax (mul_le_of_le_one_left
    (mul_nonneg h.pos o) (show |-v| ≤ 1 by rw [abs_neg,abs_of_nonneg b.1]; exact b.2))

end KSVacuum.Perturbed
