import KSVacuum.FirstStopping
import KSVacuum.EndpointBounds

/-!
# Read the endpoints of two microscopic blocks in the unpinned theory
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Physical
open Haar Transfer Bands TimeRing

variable {N m n k : ℕ} {x x₀ X δ t A : ℝ} {hm : 1 < m} {w : Costs}

namespace Microscopic
open Projection

variable (hN : 2 ≤ N) (hx : 0 < x) (hδ : 0 < δ) (ht : 0 < t)
local notation "Q" => physicalProblem hN hm hx (le_rfl : (0:ℝ) ≤ 0)
local notation "µ" => fineLaw hN hm hx (le_rfl : (0:ℝ) ≤ 0) hδ

variable (eq : duration k δ = t/x) {H : Set (Fine N 2 k)} (h : MeasurableSet H)

include eq in
theorem half_period :
    MeasurePreserving Prod.fst (µ 2 k) ((Q).pathLaw (div_pos ht hx) 2) := by
  have d := fine_marginal hN hm hx le_rfl hδ (by decide : 2 ≤ 2) k
  simpa only [eq] using d

def ends (eq : duration k δ = t/x) (h : MeasurableSet H) :
    Endpoints ((Q).edgeLaw (div_pos ht hx)) (µ 2 k) where
  left z := z.1 0
  right z := z.1 1
  first := ((Q).edge_preserving (div_pos ht hx) (show (0:Fin 2) ≠ 1 by decide)).comp
    (half_period hN hx hδ ht eq)
  last := ((Q).edge_preserving (div_pos ht hx) (show (1:Fin 2) ≠ 0 by decide)).comp
    (half_period hN hx hδ ht eq)
  regular := H
  meas := h

include eq in
theorem half_pair :
    MeasurePreserving (fun z => (z.1 0,z.1 1)) (µ 2 k) ((Q).pairLaw (div_pos ht hx)) :=
  ((Q).pair_preserving (div_pos ht hx) (show (0:Fin 2) ≠ 1 by decide)).comp
    (half_period hN hx hδ ht eq)

def tolerance (w : Costs) (x₀ : ℝ) := exp (-(64/x₀^2)) * (1/(1000000 * boxCap w x₀))

theorem circle_loss (s : (µ 2 k).real Hᶜ ≤ (µ 2 k).real univ * tolerance w x₀) :
    let e := ends (hm := hm) hN hx hδ ht eq h
    (Q).BoxLoss w x₀ ht (e.rootFraction e.left) ∧
    (Q).BoxLoss w x₀ ht (e.rootFraction e.right) := by
  let := fine_finite hN hm hx le_rfl hδ (by decide : 2 ≤ 2) k
  intro e
  exact ⟨(Q).endpoint_loss ht e e.first s,(Q).endpoint_loss ht e e.last s⟩

end Microscopic
end KSVacuum.Physical
