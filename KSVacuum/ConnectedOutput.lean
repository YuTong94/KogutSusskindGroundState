import KSVacuum.ConnectedBound
import KSVacuum.TensorEstimate

/-!
# Forgetting internal indices and collecting equal external labels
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
variable [Fintype Ω] {x : Ω → U.roots} {f : Ω → Legs U.links k}

def collect (P : Block I A Ω) (x : Ω → U.roots) (f : Ω → Legs U.links k) : Tensor U k :=
  fun y v => ∑ w, if x w = y ∧ f w = v then P.mass w else 0

theorem Bound.output (h : P.Bound α b) (ha : 0 ≤ α) (a : A)
    (s : U.roots → I) (hx : ∀ w, P.pos w a = s (x w))
    (hf : ∀ w, P.mass w ≠ 0 → (radius (U.dist (x w)) (f w):ℝ) ≤ P.diam w) :
    Bounded α (P.collect x f) b := by
  intro y
  rw [size]
  apply (weighted_sum univ (fun w v => if x w = y ∧ f w = v then P.mass w else 0)
    (weight α (U.dist y)) (fun _ => (weight_pos _ _ _).le)).trans
  apply le_trans _ (h a (s y))
  refine sum_le_sum fun w _ => ?_
  by_cases e : x w = y
  · subst y
    rw [sum_eq_single (f w)]
    · simp only [pinned,hx,and_self,↓reduceIte,bill,weight]
      by_cases q : P.mass w = 0
      · simp [q]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (hf w q) ha)) (abs_nonneg _)
    · intro v _ hv
      simp [Ne.symm hv]
    simp
  simpa [e] using (P.pin_nonneg (α:=α) a (s y) w)

theorem rooted_bound {d : I → I → ℝ} (h : P.Bound α b) (hd : P.Covers d)
    (ha : 0 ≤ α) (hk : 0 < k) (a : A) (l : Fin k → A) (s : U.roots → I)
    (hx : ∀ w, P.pos w a = s (x w))
    (hf : ∀ w i, (U.dist (x w) (f w i):ℝ) ≤ d (s (x w)) (P.pos w (l i))) :
    Bounded α (P.collect x f) b := by
  apply h.output ha a s hx
  intro w e
  have q : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup _ q (fun i => U.dist (x w) (f w i))
  rw [radius,hi]
  exact (hf w i).trans (by rw [← hx]; exact hd w e a (l i))

end Block
end KSVacuum.Local
