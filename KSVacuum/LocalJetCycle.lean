import KSVacuum.LocalJetTrace

/-!
# One application of the heat recursion costs two derivatives and no volume factor
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {U : Fields I} {t : ℕ} (geo : G.Growth V s) (hV : 0 ≤ V)
  (p : 0 < α)

structure Through (G : Grid I) (α : ℝ) (n t : ℕ) (B : ℝ) (x : I → ℝ)
    (U : Fields I) : Prop where
  pos : 0 ≤ B
  previous : ∀ u ≤ t, ∀ r, u+r ≤ 3 → Spatial G α n B x (coeff U u r)

def pairBill (V α B : ℝ) (s n : ℕ) := 2^n*B*B*price V α s
def cycleBill (V α B : ℝ) (s n : ℕ) :=
  B + (B*price V α s + 4*(4*pairBill V α B s n))

namespace Through
variable (h : Through G α (n+2) t B x U)
include geo hV p h

theorem pairs {r : ℕ} (e : t+1+r ≤ 3) :
    Spatial G (α/4) n (4*(4*pairBill V α B s n)) x
      (fun y => ∑ b ∈ range (t+1), ∑ a ∈ range (r+1),
        join (coeff U (min b t) a) (coeff U (t-b) (r-a)) y) := by
  have l := h.pos
  have c := price_nonneg hV p s
  have m : 0 ≤ pairBill V α B s n := by unfold pairBill; positivity
  have scale {k : ℕ} (z : k ≤ 3) : ((range (k+1)).card : ℝ) ≤ 4 := by
    rw [card_range]
    exact_mod_cast show k+1 ≤ 4 by omega
  refine (Spatial.sum (S := range (t+1)) (B := 4*pairBill V α B s n)
    (by positivity) ?_).weaken le_rfl le_rfl
    (mul_le_mul_of_nonneg_right (scale (by omega)) (by positivity))
  intro b hb
  rw [mem_range] at hb
  refine (Spatial.sum (S := range (r+1)) m ?_).weaken le_rfl le_rfl
    (mul_le_mul_of_nonneg_right (scale (by omega)) m)
  intro a ha
  rw [mem_range] at ha
  have i := (h.previous (min b t) (by omega) a (by omega)).weaken
    le_rfl (Nat.le_succ (n+1)) le_rfl
  have j := (h.previous (t-b) (by omega) (r-a) (by omega)).weaken
    le_rfl (Nat.le_succ (n+1)) le_rfl
  exact i.pair geo hV p j

end Through

end KSVacuum.Hessian.Coordinates
