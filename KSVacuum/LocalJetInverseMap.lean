import KSVacuum.LocalJetBack

/-!
# Localized inverse functions by induction on the derivative order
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
open Matrix
variable {R L : ℝ}

def backRate (α : ℝ) : ℕ → ℝ
  | 0 => α
  | r+1 => composeRate (backRate α r) r

def backCost (V α B R : ℝ) (s : ℕ) : ℕ → ℝ
  | 0 => R
  | r+1 => max R (composeCost V (backRate α r) (backCost V α B R s r) s r * B)

include p in
theorem back_rate (n : ℕ) : 0 < backRate α n ∧ backRate α n ≤ α := by
  induction n with
  | zero => exact ⟨p,le_rfl⟩
  | succ n ih =>
    have v := compose_rate ih.1 n
    exact ⟨v.1,v.2.trans ih.2⟩

theorem back_cost (V α B R : ℝ) (s n : ℕ) : R ≤ backCost V α B R s n := by
  cases n
  · exact le_rfl
  exact le_max_left ..

namespace ChartTest
variable [DecidableEq I] (h : ChartTest G α B L R V s n F) (a : x ∈ ball 0 R)
include h a

theorem inverse_map (e : r ≤ n+1) :
    VectorTest G (backRate (jacInvRate V α B L s n) r) r
      (backCost V (jacInvRate V α B L s n) (jacCost V α B L s n) R s r)
      (F x) (back F (closedBall 0 R)) := by
  have t := h.inverse_rate.1
  have v := h.back_smooth a
  have d (i : I) : |back F (closedBall 0 R) (F x) i| ≤ R := by
    rw [back_eq h.injective (ball_subset_closedBall a),← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp (ball_subset_closedBall a))
  induction r with
  | zero =>
    intro i
    refine ⟨contDiffAt_pi.mp v i,h.radius,?_,?_⟩
    · rintro (_|r) er j
      · rw [at_empty]
        exact d i
      omega
    intro r l j k
    have := k.isLt
    omega
  | succ r ih =>
    have w := ih (by omega)
    have u := back_rate t r
    have c := h.radius.trans (back_cost V (jacInvRate V α B L s n) (jacCost V α B L s n) R s r)
    have g := (h.inverse_matrix a).weaken h.inverse_cost u.2 (by omega : r ≤ n) le_rfl
    intro i
    apply Test.assemble (contDiffAt_pi.mp v i) ((d i).trans (back_cost ..))
      (back_rate t (r+1)).1.le
    intro j
    have y := g i j
    rw [← back_eq h.injective (ball_subset_closedBall a)] at y
    have k := y.compose u.1 h.geometry h.volume c w
    apply Test.congr _ (h.back_germ a i j)
    rw [backCost,backRate]
    apply k.weaken le_rfl le_rfl
    rw [← mul_assoc]
    exact mul_le_mul (le_max_right ..) (attenuate_mono G (compose_rate u.1 r).2 i j)
      (exp_pos _).le (h.radius.trans (le_max_left ..))

end ChartTest

end KSVacuum.Hessian.Coordinates
