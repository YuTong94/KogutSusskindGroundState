import KSVacuum.ColorLogSlope
import KSVacuum.CircleCharges

/-!
# A single Gaussian layer including its ordinary cell Jacobian

One time cell can include a full parity period. Its dimension and
Jacobian can vary from one reduction to the next.
-/

noncomputable section
open Finset Real
namespace KSVacuum.CircleLog
open Weak

variable {x A d α M a b : ℝ} {i n k : ℕ}
variable {J : Type} [Fintype J] [DecidableEq J]

structure Layer (α M a b : ℝ) where
  size : ℕ
  H : Kernel (Fin size)
  control : Fiber α M a b (complexKernel H)
  cells : ℕ
  period : 0 < cells
  spacing : ℝ
  pos : 0 < spacing
  jac : ℝ
  det : 0 < jac

namespace Layer
variable (p : Layer α M a b)

def factor (k : ℕ) (O : Rotation J) :=
  p.jac^(k*p.cells) * gaussian p.spacing (spatial (k*p.cells) O p.H)

def volume (J : Type) [Fintype J] :=
  (p.cells:ℝ) * p.size * Fintype.card J

theorem pos_factor (hk : 0 < k) (O : Rotation J) : 0 < p.factor k O := by
  have h := p.control.positive_spatial (Nat.mul_pos hk p.period) O
  have q := h.det_pos
  have r := p.pos
  have j := p.det
  rw [factor,gaussian_volume h p.pos]
  positivity

theorem slope (J : Type) [Fintype J] [DecidableEq J] :
    ∃ L : ℝ, ∀ k : ℕ, 0 < k → ∀ O : Rotation J, |log (p.factor k O) - k * L| ≤
      k * loss a b / 2 * (p.volume J * exp (-exponent α M a b * p.cells)) := by
  obtain ⟨L,g⟩ := p.control.gaussian_slope p.pos J
  refine ⟨p.cells * (log p.jac + L), fun k hk O => ?_⟩
  have j := p.det
  have t := p.period
  have v : 0 < gaussian p.spacing (spatial (k*p.cells) O p.H) :=
    pos_of_mul_pos_right (p.pos_factor hk O) (pow_nonneg j.le _)
  rw [factor,log_mul (pow_ne_zero _ j.ne') v.ne',log_pow,
    show ((k*p.cells:ℕ):ℝ) * log p.jac + log (gaussian p.spacing (spatial (k*p.cells) O p.H)) -
      k * (p.cells * (log p.jac + L)) =
      log (gaussian p.spacing (spatial (k*p.cells) O p.H)) - ((k*p.cells:ℕ):ℝ) * L by
        push_cast; ring]
  apply (g _ (Nat.mul_pos hk t) O).trans
  have z := p.control.positive
  have e : exp (-exponent α M a b * (↑(k*p.cells:ℕ):ℝ)) ≤ exp (-exponent α M a b * p.cells) := by
    rw [exp_le_exp]
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.le_mul_of_pos_left p.cells hk)
      (neg_nonpos.mpr z.1.le)
  rw [volume,Fintype.card_fin]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e
    (show 0 ≤ ((k*p.cells:ℕ):ℝ) * p.size * Fintype.card J * loss a b from
      mul_nonneg (by positivity) z.2.le)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  push_cast
  ring

end Layer
end KSVacuum.CircleLog
