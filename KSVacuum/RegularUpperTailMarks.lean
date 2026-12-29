import KSVacuum.RegularUpperTailArray

/-!
# From strip data to one marked tile or an exceptional Cartesian array
-/

noncomputable section
open Real Finset
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace RepeatedArray
variable {Z Z₁ Z₂ Z₃ M M₁ M₂ M₃ p p₁ p₂ p₃ p' p₁' p₂' p₃' k k₁ k₂ k₃ : ℝ}
  {X Y A B C D P Q E F G K a b c : ℝ}

variable {J d : ℕ}

/-- The three one-direction estimates, with a final repeated event whose
rooted probability is at most the current maximum. -/
def Marked (A P K : ℝ) (d : ℕ) :=
  ∃ (Z Z₁ Z₂ Z₃ M M₁ M₂ M₃ p₁ p₂ p₃ : ℝ) (m n l x y z : ℕ),
    d = m*n*l ∧ A ≤ M/Z ∧
    AxisStep M Z M₁ Z₁ p₁ m x K ∧ AxisStep M₁ Z₁ M₂ Z₂ p₂ n y K ∧
    AxisStep M₂ Z₂ M₃ Z₃ p₃ l z K ∧ M₃/Z₃ ≤ P ^ (x*y*z)

theorem Marked.bound (h : Marked A P K d) (u : 0 ≤ K) (p : 0 ≤ P) (a : 0 < d) :
    A ≤ (exp (14*K) * P)^d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,q,f,g,r,s⟩ := h
  exact q.trans (marked f g r u p a s)

theorem Marked.single (h : Marked A P K 1) (u : 0 ≤ K) (p : 0 ≤ P) :
    A ≤ exp (14*K) * P := by simpa only [pow_one] using h.bound u p Nat.one_pos

/-- The maximal event and the exceptional block need not live on the
same repeated torus. The block reflection exponent is still 1/d. -/
def Block (A P Q K : ℝ) (J : ℕ) :=
  ∃ (d : ℕ) (B : ℝ), 0 < d ∧ J = 8*d ∧ 0 ≤ B ∧
    A ≤ (P^J) ^ (1 - 1/(d:ℝ)) * B ^ (1/(d:ℝ)) ∧ Marked B Q K d

theorem Block.bound (h : Block A P Q K J) (u : 0 ≤ K) (p : 0 ≤ P) (q : 0 ≤ Q) :
    A ≤ P ^ (J-8) * (exp (14*K) * Q) := by
  obtain ⟨_,_,a,b,c,h,m⟩ := h
  exact exceptional_power p q c a b h (m.bound u q a)

end RepeatedArray

end KSVacuum.Haar.Forest.Rect.Mesh
