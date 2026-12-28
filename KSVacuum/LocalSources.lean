import KSVacuum.LocalContractions

/-!
# Bounded sources from sums of connected expressions

Reading out an external tensor forgets all its internal indices and
can aggregate multiple configurations at each coefficient.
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

inductive Source (t : Ladder) (F : t.ListData) (N r m : ℕ) (α C : ℝ) (U : Level) (k : ℕ) :
    Tensor U k → ℕ → Prop where
  | term {I A Ω : Type} [Fintype Ω] {d : I → I → ℝ} {P : Block I A Ω} {n : ℕ}
      {x : Ω → U.roots} {f : Ω → Legs U.links k}
      (hd : Distance d) (e : t.Built F N r m α C d P n)
      (a : A) (l : Fin k → A) (s : U.roots → I)
      (hx : ∀ w, P.pos w a = s (x w))
      (hf : ∀ w i, (U.dist (x w) (f w i):ℝ) ≤ d (s (x w)) (P.pos w (l i))) :
      Source t F N r m α C U k (P.collect x f) n
  | add {X Y : Tensor U k} {i j : ℕ} (hx : Source t F N r m α C U k X i)
      (hy : Source t F N r m α C U k Y j) : Source t F N r m α C U k (X+Y) (i+j+1)

theorem Source.bound {Y : Tensor U k} (h : t.Source F N r m α C U k Y n)
    (hk : 0 < k) (ha : 0 < α) (hc : 0 ≤ C) (hb : 0 ≤ b) (l : t.Through α N F r b) :
    Bounded α Y (price α C b m ^ n) := by
  have hz := price_two α C b m
  have hp : 1 ≤ price α C b m := by linarith
  induction h with
  | term hd e a g s hx hf =>
    obtain ⟨cover,bound⟩ := e.control hd ha hc hb l
    exact Block.rooted_bound bound cover ha.le hk a g s hx hf
  | @add X Y i j _ _ ih jh =>
    apply (ih.add jh).mono
    rw [pow_succ]
    have q := pow_le_pow_right₀ hp (show i ≤ i+j by omega)
    have w := pow_le_pow_right₀ hp (show j ≤ i+j by omega)
    have v : 0 ≤ price α C b m ^ (i+j) := pow_nonneg (by linarith) _
    nlinarith

theorem from_sources (u : t.Uniform C α N) (ha : 0 < α) (hc : 0 ≤ C)
    {Q : ℝ} (base : ∀ i ≤ N, Bounded α (F 0 2 i) Q)
    (step : ∀ j k, Listed j k → (j,k) ≠ (0,2) → t.Recurrence N j (F j k) (G j k))
    (src : ∀ j k, Listed j k → (j,k) ≠ (0,2) → ∀ i ≤ N, ∃ a ≤ n,
      t.Source F N (rank j k) m α C (t.level i) k (G j k i) a)
    (l : Listed j k) (hi : i ≤ N) :
    Bounded α (F j k i) (cap C α Q (fun _ b => price α C b m ^ n) 55) := by
  apply t.closure u hc ha (F:=F) (G:=G) _ l hi
  refine ⟨base,step,?_⟩
  intro j k e h b hb prior i hi
  obtain ⟨a,w,g⟩ := src j k e h i hi
  apply (g.bound (lt_of_lt_of_le (by decide : 0 < 2) e.1) ha hc hb prior).mono
  exact pow_le_pow_right₀ (by linarith [price_two α C b m]) w

end Ladder
end KSVacuum.Local
