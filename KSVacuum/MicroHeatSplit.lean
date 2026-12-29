import KSVacuum.MicroHeatObserveAt

/-!
# Marginalizing the observations on the two sides of a fixed time
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open TimeRing

theorem clock_split (s : ℝ) (n : ℕ) (j : Fin (n+1)) :
    clock s j.val + clock s (n-j.val) = clock s (n+1) := by
  have e : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  unfold clock
  rw [Nat.cast_sub e,Nat.cast_add,Nat.cast_one]
  ring

theorem marked_split {s : ℝ} (hs : 0 < s) (u : s ≤ 1)
    {g : GroupQ → ℝ} (hg : Continuous g) (n : ℕ) (j : Fin (n+1)) :
    markedIntegral s n j g =
      chain probability (oneLink (clock s j.val)) (markedKernel (clock s (n-j.val)) g) := by
  induction n with
  | zero =>
    have e : j = 0 := by omega
    subst j
    rw [marked_first hs u hg,Fin.val_zero,Nat.sub_zero,clock_zero]
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      rw [marked_first hs u hg,Fin.val_zero,Nat.sub_zero,clock_zero]
    | succ j =>
      rw [marked_succ hs u hg,ih,← chain_assoc probability probability
        (oneLink_continuous hs) (oneLink_continuous (clock_pos hs j.val))
        (marked_continuous (clock_pos hs (n-j.val)) hg),
        free_chain hs (clock_pos hs j.val),Fin.val_succ,Nat.succ_sub_succ_eq_sub,clock_step]

theorem interior_law {T : ℝ} (ht : 0 < T) (v : T ≤ 1)
    {g : GroupQ → ℝ} (hg : Continuous g) (n : ℕ) (j : Fin (n+n+1))
    (p q : GroupQ) :
    ∃ t u : ℝ, 0 < t ∧ 0 < u ∧ t+u = T ∧
      (∫ z, chainDensity (bridgeStep T n) p q z * g (z j) ∂base probability (n+n+1)) =
      ∫ x, oneLink t p x * (g x * oneLink u x q) ∂probability := by
  have h := bridgeStep_pos ht n
  refine ⟨_,_,clock_pos h j.val,clock_pos h (n+n-j.val),?_,?_⟩
  · rw [clock_split _ (n+n) j,clock_double,bridge_clock]
  exact congrFun (congrFun (marked_split h ((bridgeStep_le ht n).trans v) hg _ j) p) q

end KSVacuum.Physical.PW.Micro
