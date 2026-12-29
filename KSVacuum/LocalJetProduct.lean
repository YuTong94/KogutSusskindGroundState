import KSVacuum.LocalJetTest

/-!
# A mixed product estimate for one marked leg, including repeated directions
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}

namespace Test

theorem unweighted (a : Test x n w B f) (b : Test x n w C g) (j : Fin n → I) :
    |entry (fun y => f y*g y) x j| ≤ 2^n * B * C := by
  induction n generalizing f g with
  | zero =>
    rw [at_empty,abs_mul,pow_zero,one_mul]
    exact mul_le_mul a.value b.value (abs_nonneg _) a.pos
  | succ n ih =>
    rw [last_product a.smooth b.smooth]
    have e := Nat.le_succ n
    apply (combine (ih (a.derivative _) (b.mono e) (Fin.init j))
      (ih (a.mono e) (b.derivative _) (Fin.init j))).trans_eq
    ring

theorem weighted (a : Test x n w B f) (b : Test x n w C g) (j : Fin n → I) (u : Fin n) :
    |entry (fun y => f y*g y) x j| ≤ 2^n * B * C * w (j u) := by
  induction n generalizing f g with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    rw [last_product a.smooth b.smooth]
    have e := Nat.le_succ n
    refine Fin.lastCases ?_ (fun i => ?_) u
    · exact (combine (unweighted (a.charged _) (b.plain.mono e) (Fin.init j))
        (unweighted (a.plain.mono e) (b.charged _) (Fin.init j))).trans_eq (by ring)
    apply (combine (ih (a.derivative _) (b.mono e) (Fin.init j) i)
      (ih (a.mono e) (b.derivative _) (Fin.init j) i)).trans_eq
    simp only [Fin.init]
    ring

theorem product (a : Test x n w B f) (b : Test x n w C g) :
    Test x n w (2^n * B * C) (fun y => f y*g y) := by
  have p := a.pos
  have q := b.pos
  have cost (r : ℕ) (e : r ≤ n) : (2:ℝ)^r * B * C ≤ 2^n * B * C := by gcongr; norm_num
  refine ⟨a.smooth.mul b.smooth,by positivity,fun r e j =>
    (unweighted (a.mono e) (b.mono e) j).trans (cost r e),?_⟩
  intro r e j i
  by_cases z : 0 ≤ w (j i)
  · exact (weighted (a.mono e) (b.mono e) j i).trans
      (mul_le_mul_of_nonneg_right (cost r e) z)
  have h : B = 0 := by
    have v := (abs_nonneg _).trans (a.leg r e j i)
    nlinarith
  exact (weighted (a.mono e) (b.mono e) j i).trans_eq (by simp [h])

end Test

end KSVacuum.Hessian.Coordinates
