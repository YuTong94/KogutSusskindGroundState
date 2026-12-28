import KSVacuum.TensorClosure
import KSVacuum.CompressedBound

/-!
# Connected source expressions built from previously computed entries

An atom can be a uniformly controlled chart kernel, or a differentiation
of an earlier entry with polynomially many possible paths and roots.
Products require an attachment, with further identifications allowed.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}
open scoped Classical
variable {A B H X Y Z : Type}

variable {U V W : Level}
variable {I Ω Ξ : Type} {b c : ℝ}
namespace Ladder

variable {t : Ladder} {F G : t.ListData} {N : ℕ} {d : I → I → ℝ}

structure Distance (d : I → I → ℝ) : Prop where
  nonneg : ∀ i l, 0 ≤ d i l
  triangle : ∀ i l j, d i j ≤ d i l + d l j

inductive Built (t : Ladder) (F : t.ListData) (N r m : ℕ) (α C : ℝ) (d : I → I → ℝ) :
    {A Ω : Type} → [Fintype Ω] → Block I A Ω → ℕ → Prop where
  | chart {A Ω : Type} [Fintype Ω] {P : Block I A Ω}
      (cover : P.Covers d) (bound : P.Bound α C) : Built t F N r m α C d P 1
  | path {A Ω : Type} [Fintype Ω] {P : Block I A Ω} {j k i : ℕ} {p : ℝ}
      {x : Ω → (t.level i).roots} {f : Ω → Legs (t.level i).links k}
      (level : i ≤ N) (entry : Listed j k) (prior : rank j k < r) (large : 5 ≤ p)
      (cover : P.Covers d) (expansion : P.Expansion x f (F j k i) C p m) :
      Built t F N r m α C d P 1
  | attach {A B Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] {P : Block I A Ω} {Q : Block I B Ξ}
      {i j : ℕ} (a : A) (b : B) {g : Ω → Ξ → ℝ} (hg : ∀ u v, |g u v| ≤ 1)
      (left : Built t F N r m α C d P i) (right : Built t F N r m α C d Q j) :
      Built t F N r m α C d (P.join Q a b g) (i+j)

def price (α C b : ℝ) (m : ℕ) :=
  max 2 (max C (fixedPrice α C m * b * (1-exp (-α/10))⁻¹))

theorem price_two (α C b : ℝ) (m : ℕ) : 2 ≤ price α C b m := le_max_left _ _

theorem Built.control [Fintype Ω] {P : Block I A Ω} (h : t.Built F N r m α C d P n)
    (hd : Distance d) (ha : 0 < α) (hc : 0 ≤ C) (hb : 0 ≤ b) (l : t.Through α N F r b) :
    P.Covers d ∧ P.Bound α (price α C b m ^ n) := by
  have hp : 0 < price α C b m := by linarith [price_two α C b m]
  induction h with
  | chart cover bound =>
    rw [pow_one]
    exact ⟨cover,fun a i => (bound a i).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  | @path A Ω _ P j k i p x f level entry prior large cover expansion =>
    have w := expansion.bound (l _ _ entry prior _ level) hb hc ha large
    rw [pow_one]
    refine ⟨cover,?_⟩
    intro a y
    apply le_trans _ ((w a y).trans ((le_max_right _ _).trans (le_max_right _ _)))
    apply sum_le_sum
    intro u _
    by_cases h : P.mass u = 0
    · simp [Block.pinned,Block.bill,h]
    have z := (hd.nonneg _ _).trans (cover u h a a)
    unfold Block.pinned Block.bill
    split
    · gcongr
      linarith
    exact le_rfl
  | attach a z hg _ _ ih jh =>
    rw [pow_add]
    exact ⟨Block.covers_join _ _ hd.nonneg hd.triangle ih.1 jh.1 a z _,
      ih.2.join jh.2 (by positivity) (by positivity) a z hg⟩

end Ladder
end KSVacuum.Local
