import KSVacuum.ImplementParseval

/-!
# Allocating precision across registers and repeated clocks
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection.Implementation
open KSVacuum.Measurement.Fourier

set_option maxRecDepth 8000

variable {α β κ ι : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {δ η : ℝ}
variable [CompleteSpace E] {H : E →L[ℂ] E} {B : ℝ} {n S p : ℕ}

def target (A p : ℕ) := p + Nat.clog 2 (A * count A p) + 6

theorem budget (A p : ℕ) :
    4 * (A * (count A p * accuracy (target A p))) ≤ accuracy p/16 := by
  have h : (A:ℝ) * count A p ≤ (2:ℝ)^Nat.clog 2 (A * count A p) := by
    exact_mod_cast Nat.le_pow_clog (by decide) _
  rw [← mul_assoc (A:ℝ)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
    (accuracy_pos (target A p)).le) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  rw [accuracy,accuracy,target,pow_add,pow_add,show (1/2:ℝ)^Nat.clog 2 (A * count A p) =
    (2^Nat.clog 2 (A * count A p) : ℝ)⁻¹ by rw [one_div,inv_pow]]
  field_simp
  ring

theorem target_bound (A p : ℕ) :
    target A p ≤ p+Nat.clog 2 A+Nat.clog 2 (count A p)+6 := by
  have h : A * count A p ≤ 2^(Nat.clog 2 A+Nat.clog 2 (count A p)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
  have k := (Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ))).mpr h
  unfold target
  omega

structure ApproxClock (H : E →L[ℂ] E) (B : ℝ) (S p : ℕ) where
  map : Fin (bins B S) → E →L[ℂ] E
  contract : ∀ i x, ‖map i x‖ ≤ ‖x‖
  error : ∀ i x, ‖map i x-controlled B i.val H x‖ ≤ accuracy p * ‖x‖

variable (G : ApproxClock H B S p)

omit [CompleteSpace E] in
theorem ApproxClock.contraction :
    Contracts (run (fourier G.map)) :=
  fourier_contract (bins_pos _ _) G.contract

theorem ApproxClock.near :
    Approximates (run (fourier G.map)) (run (readout H B : Fin (bins B S) → _)) (accuracy p) := by
  rw [← standard]
  exact fourier_near (bins_pos _ _) G.error

theorem exact_contract (h : H.toLinearMap.IsSymmetric) (B : ℝ) (S : ℕ) :
    Contracts (run (readout H B : Fin (bins B S) → _)) := by
  rw [← standard]
  apply fourier_contract (bins_pos _ _)
  intro i x
  rw [controlled,smul_apply,norm_smul,norm_turn,one_mul]
  exact apply_contract (Simulation.pulse_contract h _) _

end KSVacuum.Measurement.Selection.Implementation
