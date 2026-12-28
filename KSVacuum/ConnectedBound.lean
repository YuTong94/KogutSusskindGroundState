import KSVacuum.MarkedKernel

/-!
# Submultiplicativity of connected contraction bounds
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}
open scoped Classical
variable {A B H X Y Z : Type}

variable {U V W : Level}
variable {I Ω Ξ : Type} {b c : ℝ}
namespace Block
variable {P : Block I A Ω} {Q : Block I B Ξ}

variable {a : A} {z : B} {g : Ω → Ξ → ℝ}

theorem bill_join (hg : ∀ u v, |g u v| ≤ 1) (u : Ω) (v : Ξ) :
    (P.join Q a z g).bill α (u,v) ≤ P.bill α u * Q.bill α v := by
  by_cases h : P.pos u a = Q.pos v z
  · simp only [bill,join,h,↓reduceIte,mul_add,exp_add,abs_mul]
    have t := mul_le_of_le_one_left
      (show 0 ≤ (exp (α*P.diam u)*|P.mass u|) * (exp (α*Q.diam v)*|Q.mass v|) by positivity)
      (hg u v)
    convert t using 1
    ring
  simp [bill,join,h]
  positivity

theorem pin_first (hg : ∀ u v, |g u v| ≤ 1) (r : A) (i : I) (u : Ω) (v : Ξ) :
    (P.join Q a z g).pinned α (.inl r) i (u,v) ≤
      P.pinned α r i u * Q.pinned α z (P.pos u a) v := by
  by_cases h : P.pos u a = Q.pos v z
  · by_cases q : P.pos u r = i
    · simpa [pinned,q,h,show (P.join Q a z g).pos (u,v) (.inl r) = P.pos u r from rfl] using
        (bill_join (P:=P) (Q:=Q) (a:=a) (z:=z) (α:=α) hg u v)
    simp [pinned,join,q]
  simp [pinned,bill,join,h,Ne.symm h]

theorem pin_second (hg : ∀ u v, |g u v| ≤ 1) (r : B) (i : I) (u : Ω) (v : Ξ) :
    (P.join Q a z g).pinned α (.inr r) i (u,v) ≤
      P.pinned α a (Q.pos v z) u * Q.pinned α r i v := by
  by_cases h : P.pos u a = Q.pos v z
  · by_cases q : Q.pos v r = i
    · simpa [pinned,q,h,show (P.join Q a z g).pos (u,v) (.inr r) = Q.pos v r from rfl] using
        (bill_join (P:=P) (Q:=Q) (a:=a) (z:=z) (α:=α) hg u v)
    simp [pinned,join,q]
  simp [pinned,bill,join,h]

variable [Fintype Ω] [Fintype Ξ]

theorem Bound.join (hp : P.Bound α b) (hq : Q.Bound α c)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (a : A) (z : B) (hg : ∀ u v, |g u v| ≤ 1) :
    (P.join Q a z g).Bound α (b*c) := by
  rintro (r|r) i <;> rw [Fintype.sum_prod_type]
  · apply le_trans _ (mul_le_mul_of_nonneg_right (hp r i) hc)
    rw [sum_mul]
    refine sum_le_sum fun u _ => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (hq z (P.pos u a)) (P.pin_nonneg _ _ _))
    rw [mul_sum]
    exact sum_le_sum fun v _ => pin_first hg r i u v
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hq r i) hb)
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (hp a (Q.pos v z)) (Q.pin_nonneg _ _ _))
  rw [sum_mul]
  exact sum_le_sum fun u _ => pin_second hg r i u v

end Block
end KSVacuum.Local
