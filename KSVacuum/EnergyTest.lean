import KSVacuum.MedianEnergy
import Mathlib.Analysis.Complex.Basic

/-!
# Response of the repeated threshold measurement on an eigenstate

A detector records a numerical estimate in a finite register. Its
amplitudes, including phases, are retained for the coherent version.
-/

noncomputable section
open Finset
namespace KSVacuum.Measurement

structure Detector (α : Type) [Fintype α] where
  value : α → ℝ
  amplitude : ℝ → α → ℂ
  unit : ∀ x, ∑ i, ‖amplitude x i‖^2 = 1

namespace Detector
variable {α : Type} [Fintype α] (D : Detector α) {x d a t ε g : ℝ} {p : ℕ}

def law (x : ℝ) : Law α := ⟨fun i => ‖D.amplitude x i‖^2,fun _ => sq_nonneg _,D.unit x⟩

def Accurate (x d : ℝ) := 49/50 ≤ (D.law x).prob (fun i => |D.value i-x| ≤ d)

def passes (p : ℕ) (t : ℝ) (w : Fin (rounds p) → α) := majority (fun i => D.value i ≤ t) w

def response (p : ℕ) (t x : ℝ) :=
  ((D.law x).iid (rounds p)).prob (D.passes p t)

theorem response_bounds (p : ℕ) (t x : ℝ) :
    0 ≤ D.response p t x ∧ D.response p t x ≤ 1 :=
  ⟨Law.prob_nonneg _ _,Law.prob_le_one _ _⟩

theorem ground_response (h : D.Accurate a d) (ht : |t-a| ≤ d) (he : (1/2:ℝ)^p ≤ ε) :
    |D.response p (t+2*d) a - 1| ≤ ε/100 := by
  have ha : 29/50 ≤ (D.law a).prob (fun i => D.value i ≤ t+2*d) := by
    apply le_trans (b := (49:ℝ)/50) (by norm_num)
    apply le_trans h
    apply Law.prob_mono
    intro i hi
    linarith [(abs_le.mp hi).2,(abs_le.mp ht).1]
  have k := majority_bits _ ha he
  have m := (D.response_bounds p (t+2*d) a).2
  rw [abs_of_nonpos (sub_nonpos.mpr m)]
  change 1-ε/100 ≤ D.response p (t+2*d) a at k
  linarith

theorem excited_response (h : D.Accurate x d) (ht : |t-a| ≤ d)
    (hd : 4*d < g) (hx : a+g ≤ x) (he : (1/2:ℝ)^p ≤ ε) :
    |D.response p (t+2*d) x| ≤ ε/100 := by
  have h₀ := (threshold ht hd hx).2
  have ha : 29/50 ≤ (D.law x).prob (fun i => ¬D.value i ≤ t+2*d) := by
    apply le_trans (b := (49:ℝ)/50) (by norm_num)
    apply le_trans h
    apply Law.prob_mono
    intro i hi
    linarith [(abs_le.mp hi).1]
  have k := majority_bits _ ha he
  rw [abs_of_nonneg (D.response_bounds _ _ _).1]
  have e : 1-ε/100 ≤ ((D.law x).iid (rounds p)).prob (fun w => ¬D.passes p (t+2*d) w) :=
    k.trans (Law.prob_mono _ fun _ hw => majority_not hw)
  rw [Law.complement] at e
  unfold response
  linarith

end Detector
end KSVacuum.Measurement
