import KSVacuum.VarianceRootExpansion
import KSVacuum.VarianceRootSpatial

/-!
# A uniform estimate per retained root through the ordered variance recursion
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

variable {I : Type} [Fintype I] {x : I → ℝ} {f g : (I → ℝ) → ℝ}
  {p : (I → ℝ) → I → ℝ} {i : I} {U A : Fields I} {r s n : ℕ}
open Hessian Hessian.Coordinates
variable {G : Hessian.Grid I} {B C V α β : ℝ} {d t : ℕ}
  (geo : G.Growth V d) (v : 0 ≤ V) (e : 0 < α)

structure Tracked (G : Hessian.Grid I) (α : ℝ) (n t : ℕ) (B : ℝ) (x : I → ℝ)
    (U A : Fields I) (i : I) : Prop where
  all : Through G α n t B x U
  one : ∀ s ≤ t, ∀ r, s+r ≤ 3 → Test x n (attenuate G α i) B (portion U A s r)

def stepCost (V α B : ℝ) (d n : ℕ) :=
  max (cycleBill V α B d n)
    (B + (B*price V α d + 4*(4*rootPairCost V α B B d n)))

namespace Tracked
variable (a : Tracked G α (n+2) t B x U A i)
include geo v e a

theorem pairs (l : t+1+r ≤ 3) :
    Test x n (attenuate G (α/4) i) (4*(4*rootPairCost V α B B d n))
      (fun y => ∑ b ∈ range (t+1), ∑ c ∈ range (r+1),
        join (portion U A (min b t) c) (coeff U (t-b) (r-c)) y) := by
  have b := a.all.pos
  have u := price_nonneg v (half_pos e) d
  have m : 0 ≤ rootPairCost V α B B d n := by unfold rootPairCost; positivity
  have dim {j : ℕ} (q : j ≤ 3) : ((range (j+1)).card : ℝ) ≤ 4 := by
    rw [card_range]
    exact_mod_cast show j+1 ≤ 4 by omega
  refine (finite_root (S := range (t+1)) (B := 4*rootPairCost V α B B d n)
    ?_).weaken le_rfl le_rfl (mul_le_mul_of_nonneg_right (dim (by omega)) (by positivity))
  intro b hb
  rw [mem_range] at hb
  refine (finite_root (S := range (r+1)) (B := rootPairCost V α B B d n)
    ?_).weaken le_rfl le_rfl (mul_le_mul_of_nonneg_right (dim (by omega)) m)
  intro c hc
  rw [mem_range] at hc
  exact root_pair geo v e
    ((a.one (min b t) (by omega) c (by omega)).mono (Nat.le_succ (n+1)))
    ((a.all.previous (t-b) (by omega) (r-c) (by omega)).weaken
      le_rfl (Nat.le_succ (n+1)) le_rfl)

theorem advance : Tracked G (α/4) n (t+1) (stepCost V α B d n) x U A i := by
  have b := a.all.pos
  have u := price_nonneg v (half_pos e) d
  have c := price_nonneg v e d
  have m : 0 ≤ rootPairCost V α B B d n := by unfold rootPairCost; positivity
  have l := a.all.advance geo v e
  have k : cycleBill V α B d n ≤ stepCost V α B d n := le_max_left ..
  have z : B ≤ stepCost V α B d n := le_trans (le_add_of_nonneg_right (by positivity))
    (le_max_right ..)
  refine ⟨⟨l.pos.trans k,fun s hs r hr =>
    (l.previous s hs r hr).weaken le_rfl le_rfl k⟩,?_⟩
  intro s hs r hr
  rcases Nat.eq_or_lt_of_le hs with h|h
  · subst s
    have y := root_lap geo v e (a.one t le_rfl r (by omega))
    have q := root_sub y (a.pairs geo v e hr)
    have w : |(2*((t:ℝ)+1))⁻¹| ≤ 1 := by
      rw [abs_of_pos (by positivity),inv_le_one₀ (by positivity)]
      linarith [(Nat.cast_nonneg (α := ℝ) t)]
    rw [portion]
    simp only [div_eq_inv_mul]
    exact (q.scale _).weaken (le_of_eq (by ring)) le_rfl
      ((mul_le_of_le_one_left q.pos w).trans ((le_add_of_nonneg_left b).trans (le_max_right ..)))
  exact (a.one s (by omega) r hr).weaken (by linarith) (by omega) z

end Tracked

def rootedCost (V α B : ℝ) (d n : ℕ) :=
  let B₁ := stepCost V α B d (n+4)
  let B₂ := stepCost V (α/4) B₁ d (n+2)
  stepCost V (α/4/4) B₂ d n

include geo v e in
theorem rooted_derivatives (b : 0 ≤ B)
    (g : ∀ r ≤ 3, Spatial G α (n+6) B x (U r))
    (f : ∀ r ≤ 3, Test x (n+6) (attenuate G α i) B (A r)) :
    Tracked G (α/4/4/4) n 3 (rootedCost V α B d n) x U A i := by
  have z : Tracked G α (n+6) 0 B x U A i := by
    refine ⟨⟨b,?_⟩,?_⟩
    · intro s hs r hr
      rw [Nat.eq_zero_of_le_zero hs,initial]
      exact g r (by omega)
    intro s hs r hr
    rw [Nat.eq_zero_of_le_zero hs,seed]
    exact f r (by omega)
  have y := z.advance geo v e
  have u := y.advance geo v (by positivity)
  exact u.advance geo v (by positivity)

end KSVacuum.Perturbed.Variance.Roots
