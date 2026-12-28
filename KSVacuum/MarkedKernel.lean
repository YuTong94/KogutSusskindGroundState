import KSVacuum.TensorLevel

/-!
# Connected contractions with a prescribed marked index

An assignment ω carries the locations of all the labels, a bound for their
diameter and a signed coefficient. Multiple assignments of the internal
variables to the same external indices are kept separate.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}
open scoped Classical
variable {A B H X Y Z : Type}

variable {U V W : Level}
variable {I Ω Ξ : Type} {b c : ℝ}

structure Block (I A Ω : Type) where
  pos : Ω → A → I
  diam : Ω → ℝ
  mass : Ω → ℝ

namespace Block
variable (P : Block I A Ω) (Q : Block I B Ξ)

def Covers (d : I → I → ℝ) : Prop :=
  ∀ w, P.mass w ≠ 0 → ∀ i j, d (P.pos w i) (P.pos w j) ≤ P.diam w

def bill (α : ℝ) (w : Ω) := exp (α*P.diam w)*|P.mass w|

def pinned (α : ℝ) (a : A) (i : I) (w : Ω) :=
  if P.pos w a = i then P.bill α w else 0

def Bound [Fintype Ω] (α b : ℝ) : Prop :=
  ∀ a i, ∑ w, P.pinned α a i w ≤ b

theorem bill_nonneg (w : Ω) : 0 ≤ P.bill α w := by unfold bill; positivity

theorem pin_nonneg (a : A) (i : I) (w : Ω) : 0 ≤ P.pinned α a i w := by
  unfold pinned
  split
  · exact P.bill_nonneg _
  exact le_rfl

/-- A spanning-tree attachment. The multiplier may enforce any further
identifications or cutoffs. -/
def join (a : A) (b : B) (m : Ω → Ξ → ℝ) : Block I (A ⊕ B) (Ω × Ξ) where
  pos p := Sum.elim (P.pos p.1) (Q.pos p.2)
  diam p := P.diam p.1 + Q.diam p.2
  mass p := if P.pos p.1 a = Q.pos p.2 b then m p.1 p.2 * P.mass p.1 * Q.mass p.2 else 0

theorem covers_join {d : I → I → ℝ} (hd : ∀ i j, 0 ≤ d i j)
    (ht : ∀ i j k, d i k ≤ d i j + d j k) (l : P.Covers d) (h : Q.Covers d)
    (a : A) (b : B) (m : Ω → Ξ → ℝ) : (P.join Q a b m).Covers d := by
  rintro ⟨u,v⟩ hm
  have e : P.pos u a = Q.pos v b := by
    by_contra t
    exact hm (by simp [join,t])
  have f : P.mass u ≠ 0 := by intro z; exact hm (by simp [join,z])
  have g : Q.mass v ≠ 0 := by intro z; exact hm (by simp [join,z])
  have hP : 0 ≤ P.diam u := (hd _ _).trans (l u f a a)
  have hQ : 0 ≤ Q.diam v := (hd _ _).trans (h v g b b)
  rintro (i|i) (j|j) <;> simp only [join,Sum.elim_inl,Sum.elim_inr]
  · exact (l u f i j).trans (le_add_of_nonneg_right hQ)
  · have t := ht (P.pos u i) (P.pos u a) (Q.pos v j)
    apply t.trans
    exact add_le_add (l u f i a) (by rw [e]; exact h v g b j)
  · have t := ht (Q.pos v i) (Q.pos v b) (P.pos u j)
    apply t.trans
    rw [add_comm (P.diam u)]
    exact add_le_add (h v g i b) (by rw [← e]; exact l u f a j)
  exact (h v g i j).trans (le_add_of_nonneg_left hP)

end Block
end KSVacuum.Local
