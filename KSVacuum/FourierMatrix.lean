import KSVacuum.FourierCenter
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A Fourier row bound under matrix products and traces
-/

noncomputable section
open Finset Real Filter Topology
namespace KSVacuum.CircleLog
open Uneven.Slab

variable {T U n : ℕ} {α b c a M s t : ℝ} {f g : ℝ → ℂ}
variable {I : Type} [Fintype I] [DecidableEq I]
variable {R S : ℝ → Matrix I I ℂ} {A : Matrix I I ℂ}

def Rows (α M : ℝ) (R : ℝ → Matrix I I ℂ) :=
  ∃ w : I → I → ℝ, (∀ i j, Weighted α (w i j) (fun t => R t i j)) ∧ ∀ i, ∑ j, w i j ≤ M

namespace Rows

omit [DecidableEq I] in
theorem mul (ha : 0 ≤ α) (hb : 0 ≤ b) (h : Rows α a R) (q : Rows α b S) :
    Rows α (a*b) (fun t => R t * S t) := by
  obtain ⟨v,h,e⟩ := h
  obtain ⟨w,q,l⟩ := q
  refine ⟨fun i j => ∑ k, v i k * w k j,?_,?_⟩
  · intro i j
    simp only [Matrix.mul_apply]
    exact Weighted.sum _ (f:=fun k t => R t i k * S t k j)
      (fun k _ => (h i k).mul ha (q k j))
  intro i
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (e i) hb)
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (l k) (h i k).nonneg

theorem one (I : Type) [Fintype I] [DecidableEq I] (α : ℝ) :
    Rows α 1 (fun _ => (1 : Matrix I I ℂ)) := by
  refine ⟨fun i j => ‖(1 : Matrix I I ℂ) i j‖,fun i j => Weighted.const _ _,?_⟩
  intro i
  simp [Matrix.one_apply,apply_ite (fun z : ℂ => ‖z‖)]

theorem pow (ha : 0 ≤ α) (hm : 0 ≤ M) (h : Rows α M R) (n : ℕ) :
    Rows α (M^n) (fun t => (R t)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one I α
  | succ n ih => simp only [pow_succ]; exact mul ha hm ih h

omit [DecidableEq I] in
theorem trace (h : Rows α M R) :
    Weighted α (Fintype.card I*M) (fun t => (R t).trace) := by
  obtain ⟨v,w,e⟩ := h
  have z (i : I) : v i i ≤ M := (single_le_sum (f := v i)
    (fun j _ => (w i j).nonneg) (mem_univ i)).trans (e i)
  have b := Weighted.sum univ (f:=fun i t => R t i i) (b:=fun _ => M)
    (fun i _ => (w i i).mono (z i))
  simpa [Matrix.trace] using b

end Rows

end KSVacuum.CircleLog
