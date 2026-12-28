import KSVacuum.ImplementExecute
import KSVacuum.TaylorSimulation
import KSVacuum.CodeReadout

/-!
# Using the amplified Taylor circuit for each controlled time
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
open LCU
variable [FiniteDimensional ℂ E] (d : Decomposition ι H) (t : ℝ) (p : ℕ)

structure Segments where
  step : d.Registers t p →L[ℂ] d.Registers t p
  contract : ‖step‖ ≤ 1
  error : ‖step-d.step t p‖ ≤ allowance p (d.count t)

private theorem zero_error {F : Type} [NormedAddCommGroup F] (x : F) {a : ℝ} (ha : 0 ≤ a) :
    ‖x-x‖ ≤ a := by rw [sub_self,norm_zero]; exact ha

def exactSegments : Segments d t p where
  step := d.step t p
  contract := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w =>
    (norm_unitary ((d.segment t).circuit_unitary _) w).trans_le (by rw [one_mul])
  error := zero_error (d.step t p) (a := allowance p (d.count t)) (by unfold allowance; positivity)

def block (W : Segments d t p) : E →L[ℂ] E :=
  sandwich (d.input t p) (W.step ^ d.count t)

private theorem power_le {F : Type} [NormedRing F] {x : F} {k : ℕ}
    (h : ‖x‖ ≤ 1) (hk : 0 < k) : ‖x^k‖ ≤ 1 :=
  (norm_pow_le' x hk).trans (pow_le_one₀ (norm_nonneg _) h)

theorem block_bound (W : Segments d t p) : ‖block d t p W‖ ≤ 1 := by
  apply (sandwich_bound _ _).trans
  exact power_le W.contract (show 0 < d.count t by unfold Decomposition.count; omega)

theorem block_error (h : H.toLinearMap.IsSymmetric) (W : Segments d t p) :
    ‖block d t p W - Simulation.pulse t H‖ ≤ accuracy p := by
  refine Simulation.readout (ContinuousLinearMap.opNorm_le_bound _ (accuracy_pos _).le ?_)
  intro v
  exact d.simulation t p h W.contract W.error v

def taylorClock (h : H.toLinearMap.IsSymmetric) (B : ℝ) (S : ℕ)
    (W : ∀ j : Fin (bins B S), Segments d (-duration B j.val) p) :
    ApproxClock H B S p where
  map j := turn ((j.val:ℝ)/4) • block d _ p (W j)
  contract j x := by
    rw [smul_apply,norm_smul,norm_turn,one_mul]
    exact apply_contract (block_bound _ _ _ _) x
  error j x := by
    rw [controlled,smul_apply,smul_apply,← smul_sub,norm_smul,norm_turn,one_mul,← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (block_error _ _ _ h _) (norm_nonneg _))

end KSVacuum.Measurement.Selection.Implementation
