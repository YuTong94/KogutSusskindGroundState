import KSVacuum.LocalJetSlice

/-!
# Pointwise estimates that retain one chosen derivative direction
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}

structure Test (x : I → ℝ) (n : ℕ) (w : I → ℝ) (B : ℝ) (f : (I → ℝ) → ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  pos : 0 ≤ B
  bound : ∀ r ≤ n, ∀ j : Fin r → I, |entry f x j| ≤ B
  leg : ∀ r ≤ n, ∀ j : Fin r → I, ∀ a, |entry f x j| ≤ B*w (j a)

namespace Test
variable (a : Test x n w B f)
include a

theorem plain : Test x n (fun _ => 1) B f :=
  ⟨a.smooth,a.pos,a.bound,fun r e j _ => by simpa using a.bound r e j⟩

theorem value : |f x| ≤ B := by
  simpa only [at_empty] using a.bound 0 (Nat.zero_le _) Fin.elim0

theorem mono (e : r ≤ n) : Test x r w B f :=
  ⟨a.smooth,a.pos,fun _ t => a.bound _ (t.trans e),fun _ t => a.leg _ (t.trans e)⟩

omit a
variable (h : Test x (n+1) w B f)
include h

theorem derivative (i : I) : Test x n w B (grad i f) := by
  refine ⟨grad_at h.smooth i,h.pos,?_,?_⟩
  · intro r e j
    rw [← at_snoc h.smooth]
    exact h.bound _ (Nat.succ_le_succ e) _
  intro r e j a
  rw [← at_snoc h.smooth]
  simpa only [Fin.snoc_castSucc] using h.leg _ (Nat.succ_le_succ e)
    (Fin.snoc (α := fun _ => I) j i) a.castSucc

theorem charged (i : I) : Test x n (fun _ => 1) (B*w i) (grad i f) := by
  have b (r) (e : r ≤ n) (j : Fin r → I) : |entry (grad i f) x j| ≤ B*w i := by
    rw [← at_snoc h.smooth]
    simpa only [Fin.snoc_last] using h.leg _ (Nat.succ_le_succ e)
      (Fin.snoc (α := fun _ => I) j i) (Fin.last r)
  exact ⟨grad_at h.smooth i,(abs_nonneg _).trans (b 0 (Nat.zero_le _) Fin.elim0),
    b,fun r e j _ => by simpa using b r e j⟩

end Test

end KSVacuum.Hessian.Coordinates
