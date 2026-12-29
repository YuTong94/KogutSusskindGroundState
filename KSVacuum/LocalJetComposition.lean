import KSVacuum.LocalJetConvolution

/-!
# Exponential spatial estimates through nonlinear changes of coordinates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {i j : I} (p : 0 < α) {F : (I → ℝ) → I → ℝ}
  (geo : G.Growth V s) (hV : 0 ≤ V)

include geo hV p
variable (c : 0 ≤ C)
include c

theorem Test.compose (h : Test (F x) n (attenuate G α i) B f)
    (u : VectorTest G α n C x F) :
    Test x n (attenuate G (composeRate α n) i) (composeCost V α C s n*B) (f ∘ F) := by
  induction n generalizing α f B with
  | zero =>
    have b := h.pos
    rw [composeCost,one_mul]
    refine ⟨h.smooth.comp x u.smooth,b,?_,?_⟩
    · intro r l j
      have t : r = 0 := by omega
      subst r
      rw [at_empty]
      exact h.value
    intro r l j a
    have := a.isLt
    omega
  | succ n ih =>
    have a := compose_rate p (n+1)
    have m : composeRate α (n+1) ≤ α/8 := min_le_left _ _
    have y : composeRate α (n+1) ≤ composeRate (α/2) n := min_le_right _ _
    refine Test.assemble (h.smooth.comp x u.smooth)
      (h.value.trans (le_mul_of_one_le_left h.pos (compose_cost p hV c _))) a.1.le ?_
    intro j
    apply Test.congr _ (grad_chain h.smooth u.smooth j)
    rw [composeCost]
    apply Test.total _ (composition_sum p geo hV a.1.le m h.pos c
      (zero_le_one.trans (compose_cost (half_pos p) hV c n)) n i j)
    intro k
    have t := ih (half_pos p) (h.separate k)
      (u.weaken (half_le_self p.le) (Nat.le_succ n))
    have w := ((u k).separate j).weaken (m.trans (by linarith : α/8 ≤ α/2)) le_rfl le_rfl
    exact (t.weaken y le_rfl le_rfl).product (w.move a.1.le i)

theorem VectorTest.compose {Y : (I → ℝ) → I → ℝ}
    (h : VectorTest G α n B (F x) Y) (u : VectorTest G α n C x F) :
    VectorTest G (composeRate α n) n (composeCost V α C s n*B) x (Y ∘ F) :=
  fun i => (h i).compose p geo hV c u

end KSVacuum.Hessian.Coordinates
