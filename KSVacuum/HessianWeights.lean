import KSVacuum.HessianShell

/-!
# A uniform exponential conjugation for every positive resolvent
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}

def decay (α c M : ℝ) := α*c/(2*(2*M+c))

theorem decay_range (ha : 0 < α) (hc : 0 < c) (hm : 0 ≤ M) :
    0 < decay α c M ∧ decay α c M ≤ α/2 := by
  unfold decay
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith

theorem decay_small (ha : 0 < α) (hc : 0 < c) (hm : 0 ≤ M) :
    decay α c M/(α - decay α c M) * M ≤ c/2 := by
  have h : 0 < α - decay α c M := by linarith [(decay_range ha hc hm).2]
  rw [div_mul_eq_mul_div,div_le_iff₀ h]
  have e : decay α c M * (2*(2*M+c)) = α*c := div_mul_cancel₀ _ (by positivity)
  linarith [mul_pos ha hc]

structure Localized (G : Grid I) (α c M : ℝ) (H : Mat I) : Prop where
  exponent : 0 < α
  gap : 0 < c
  size : 0 ≤ M
  localize : G.Bound α M H
  positive : Lower H c

namespace Localized
variable (h : Localized G α c M H)
include h

theorem range : 0 < decay α c M ∧ decay α c M ≤ α/2 :=
  decay_range h.exponent h.gap h.size

theorem weighted (i : I) :
    Lower (conjugate H (fun j => -decay α c M*G.d i j)) (c/2) := by
  let s := decay α c M
  have w (j k : I) :
      |-s*G.d i j - -s*G.d i k| ≤ s*G.d j k := by
    rw [← mul_sub,abs_mul,abs_neg,abs_of_pos h.range.1]
    exact mul_le_mul_of_nonneg_left (G.lip i j k) h.range.1.le
  have l : 0 < α-s := by unfold s; linarith [h.range.2,h.exponent]
  have p := h.localize.schur
  have e : Schur (fun i j => exp ((s+(α-s))*G.d i j)*H i j) M := by
    rwa [show s+(α-s) = α by ring]
  exact weighted_lower h.positive (weighted_schur h.range.1.le l w e)
    (decay_small h.exponent h.gap h.size)

end Localized
end KSVacuum.Hessian
