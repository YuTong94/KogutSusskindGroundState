import KSVacuum.ImplementPrecision

/-!
# Meeting the discarded-record implementation allowance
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

variable [Nonempty κ] {v : E} (w : κ → Mixed α E) (hv : ‖v‖ = 1)
  (G : ApproxClock H B S (target (total κ p) p))

def execute : Mixed (Option (Records κ α B S p)) E :=
  complete (fun i : Seats κ p => w i.1) (estimate (clock B S) (total κ p) p) hv
    (iter_contract G.contraction (count (total κ p) p))

theorem test_implementation (h : H.toLinearMap.IsSymmetric) (k : valid κ H B S p) :
    (execute w hv G).Within (machine w k) (accuracy p/16) := by
  have h0 : 0 ≤ (count (total κ p) p:ℝ) * accuracy (target (total κ p) p) :=
    mul_nonneg (by positivity) (accuracy_pos _).le
  have q := iter_approx G.contraction (exact_contract h B S) (accuracy_pos _).le G.near
    (count (total κ p) p)
  have r : KeepsMass (repeatTest (readout H B : Fin (bins B S) → _)
      (count (total κ p) p)) := k
  have c := implementation (fun i : Seats κ p => w i.1) (estimate (clock B S) (total κ p) p)
    hv (iter_contract G.contraction _) r h0 q
  intro D
  exact (c D).trans (budget (total κ p) p)

end KSVacuum.Measurement.Selection.Implementation
