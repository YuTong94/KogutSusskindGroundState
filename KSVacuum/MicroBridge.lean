import KSVacuum.SpacetimeLaw
import KSVacuum.HeatComposition
import KSVacuum.MicroIntegral

/-!
# Integrating out a microscopic time block
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar
set_option maxHeartbeats 180000

variable {N m : ℕ} (p : Problem N m) {x u r t : ℝ}

namespace Projection

variable (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u)
local notation "P" => fullProblem hN hm hx hu
local notation "Q" => physicalProblem hN hm hx hu
local notation "τ" => Problem.pos (fullProblem hN hm hx hu)

open TimeRing
open scoped ENNReal
variable {n : ℕ}

local notation "A" => (factor hN hm hx hu)
local notation "B" => bridgeMass (law N) (temporal N)

variable (ht : 0 < t)

def duration (k : ℕ) (t : ℝ) := ((k:ℝ)+1)*t

include ht in
theorem duration_pos (k : ℕ) : 0 < duration k t := by unfold duration; positivity

theorem one_step :
    ∀ᵐ U ∂law N, ∀ᵐ V ∂law N, (Q).heatFactor ht U V =
      ∫⁻ g, A ht U V g ∂temporal N :=
  Measure.ae_ae_of_ae_prod (step_lintegral hN hm hx hu ht)

theorem coarse_step (k : ℕ) :
    ∀ᵐ U ∂law N, ∀ᵐ V ∂law N,
      (Q).heatFactor (duration_pos ht k) U V = B (A ht) k U V := by
  have m : Measurable (fun z : (Config N × Config N) × Gauge N =>
      A ht z.1.1 z.1.2 z.2) := (step_meas hN hm hx hu ht).ennreal_ofReal
  induction k with
  | zero =>
    have a : duration 0 t = t := by simp [duration]
    have e : (Q).heatFactor (duration_pos ht 0) = (Q).heatFactor ht :=
      by congr
    rw [e]
    filter_upwards [one_step hN hm hx hu ht] with U h
    filter_upwards [h] with V b
    exact b.trans (micro_zero (law N) (temporal N) m U V).symm
  | succ k ih =>
    have a : duration (k+1) t = t + duration k t := by unfold duration; push_cast; ring
    have e : (Q).heatFactor (duration_pos ht (k+1)) =
        (Q).heatFactor (add_pos ht (duration_pos ht k)) := by congr
    have r : ∀ᵐ V ∂law N, ∀ᵐ U ∂law N,
        (Q).heatFactor (duration_pos ht k) U V = B (A ht) k U V :=
      (Measure.ae_ae_comm (p := fun U V => (Q).heatFactor (duration_pos ht k) U V =
        B (A ht) k U V) (measurableSet_eq_fun
        ((Q).heatFactor_meas (duration_pos ht k)) (bridge_meas _ _ m k))).mp ih
    rw [e]
    filter_upwards [(Q).heatFactor_add ht (duration_pos ht k),
      one_step hN hm hx hu ht] with U h b
    filter_upwards [h,r] with V c d
    rw [c,bridge_step _ _ m]
    apply lintegral_congr_ae
    filter_upwards [b,d] with Z hz gz
    exact congrArg₂ (· * ·) hz gz

end Projection
end KSVacuum.Physical
