import KSVacuum.CoverKernelMarked

/-!
# Closing surplus identifications with half of the exponential reserve
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Local Local.Block
variable {X I A B Ω Ξ : Type} {G : Grid X} {α C D L : ℝ}
variable {P : Block X A Ω} {Q : Block X B Ξ}


namespace Connected

/-- All surplus equalities, including any repeated occurrences of labels. -/
def agrees (P : Block X A Ω) (p : X → I) (R : A → A → Prop) (u : Ω) :=
  ∀ a b, R a b → p (P.pos u a) = p (P.pos u b)

/-- Root the contraction at a specified occurrence before imposing further equalities. -/
def term (P : Block X A Ω) (p : X → I) (R : A → A → Prop) (a : A) (x : X)
    (u : Ω) : ℝ :=
  if P.pos u a = x ∧ agrees P p R u then P.mass u else 0

def value (P : Block X A Ω) (p : X → I) (R : A → A → Prop) (a : A) (x : X) :=
  ∑' u, term P p R a x u

variable (h : Connected G P α C)
include h

theorem summable (p : X → I) (R : A → A → Prop) (a : A) (x : X) :
    Summable (term P p R a x) := by
  refine ((h.marked a x).dominates ?_).1
  intro u
  unfold term
  split
  · next e =>
      rw [pinned,ite_eq_left e.1,Block.bill]
      by_cases z : P.mass u = 0
      · simp [z]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_exp
        (mul_nonneg h.rate ((G.nonneg _ _).trans (h.paths u z a a))))
  rw [abs_zero]
  exact P.pin_nonneg _ _ _

variable {q : Period X I} (s : q.Separated G L)
include s

theorem long_path {R : A → A → Prop} {u : Ω} (nz : P.mass u ≠ 0)
    (m : agrees P q.project R u) (n : ¬ agrees P id R u) : L ≤ P.diam u := by
  unfold agrees at n
  push Not at n
  obtain ⟨a,b,t,e⟩ := n
  exact (s _ _ (m a b t).symm (Ne.symm e)).trans (h.paths u nz a b)

theorem term_error (R : A → A → Prop) (a : A) (x : X) (u : Ω) :
    exp (α/2 * P.diam u) * |term P q.project R a x u - term P id R a x u| ≤
      exp (-(α/2)*L) * P.pinned α a x u := by
  have p : 0 ≤ exp (-(α/2)*L) * P.pinned α a x u :=
    mul_nonneg (exp_pos _).le (P.pin_nonneg _ _ _)
  by_cases i : P.pos u a = x
  · by_cases n : agrees P id R u
    · have m : agrees P q.project R u := fun a b r => congrArg q.project (n a b r)
      simpa only [term,i,n,m,and_self,ite_true,sub_self,abs_zero,mul_zero] using p
    by_cases m : agrees P q.project R u
    · by_cases nz : P.mass u = 0
      · simpa [term,nz] using p
      have w := mul_le_mul_of_nonneg_left (h.long_path s nz m n) h.rate
      rw [term,ite_eq_left ⟨i,m⟩,term,ite_eq_right (fun t => n t.2),sub_zero,pinned,ite_eq_left i,Block.bill,
        ← mul_assoc,← exp_add]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [w])) (abs_nonneg _)
    simpa [term,m,n] using p
  simpa [term,i] using p

theorem difference (R : A → A → Prop) (a : A) (x : X) :
    |value P q.project R a x - value P id R a x| ≤ exp (-(α/2)*L)*C := by
  rw [value,value,← (h.summable q.project R a x).tsum_sub (h.summable id R a x)]
  refine ((h.marked a x).scale (exp_pos (-(α/2)*L)).le).dominates ?_ |>.2
  intro u
  by_cases nz : P.mass u = 0
  · simpa [term,nz] using mul_nonneg (exp_pos (-(α/2)*L)).le (P.pin_nonneg (α:=α) a x u)
  have v : 0 ≤ P.diam u := (G.nonneg _ _).trans (h.paths u nz a a)
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _)
    (one_le_exp (mul_nonneg (div_nonneg h.rate (by norm_num : (0:ℝ) ≤ 2)) v))) (h.term_error s R a x u)

end Connected

end KSVacuum.Hessian.Cover
