import KSVacuum.QuadratureSchedule
import KSVacuum.TargetAccuracy

/-!
# Successful amplitudes for a fixed reduction candidate

A candidate uses two lists of contractions approximating the prescribed
kinetic and node pulses. The ideal lists satisfy the specification. The
specification also allows a finite synthesis with the stated errors.
-/

noncomputable section
open Module
namespace KSVacuum.Simulation
open Physical Physical.Poly Physical.Ramp Quadrature
attribute [local instance] Physical.complete
set_option maxRecDepth 8000

variable {N m S : ℕ} {hn : 0 < N} {hm : 1 < m} {X e δ : ℝ}

abbrev Register (hn : 0 < N) (S : ℕ) := ↥(band hn .full (twiceSpin S))
abbrev Gates (hn : 0 < N) (S : ℕ) := ℕ → Register hn S →L[ℂ] Register hn S

def firstList (hn : 0 < N) (hm : 1 < m) (X : ℝ) (S : ℕ) :=
  rise hn X S ((table S).isometry hn .full (degree_enough S)) ((table S).values hn hm)

def secondList (hn : 0 < N) (hm : 1 < m) (X : ℝ) (S : ℕ) :=
  fall hn X S ((table S).isometry hn .full (degree_enough S)) ((table S).values hn hm)

structure Candidate (hn : 0 < N) (hm : 1 < m) (X : ℝ) (S : ℕ) where
  P : Gates hn S
  Q : Gates hn S
  first : Synthesis (firstList hn hm X S) P (steps S) (gateTolerance S)
  second : Synthesis (secondList hn hm X S) Q (steps S) (gateTolerance S)

namespace Candidate

def exactLists (hn : 0 < N) (hm : 1 < m) (hX : 0 < X) (hS : 2 ≤ S)
    (hN : N ≤ S) (hc : 34816*D X ≤ (S:ℝ)^4) : Candidate hn hm X S where
  P := firstList hn hm X S
  Q := secondList hn hm X S
  first := ⟨((table_works hn hm hX hS hN hc).first hX hS hN
    |>.exact_synthesis _ _).contract,fun _ _ => by rw [sub_self,norm_zero]; unfold gateTolerance; positivity⟩
  second := ⟨((table_works hn hm hX hS hN hc).second hX hS hN
    |>.exact_synthesis _ _).contract,fun _ _ => by rw [sub_self,norm_zero]; unfold gateTolerance; positivity⟩

variable (c : Candidate hn hm X S)

def run (w : Register hn S) := chain c.Q (steps S) (chain c.P (steps S) w)

theorem contract (w : Register hn S) : ‖c.run w‖ ≤ ‖w‖ := by
  have b {G : Gates hn S} (h : ∀ i < steps S, ‖G i‖ ≤ 1) (v : Register hn S) :
      ‖chain G (steps S) v‖ ≤ ‖v‖ :=
    ((chain G (steps S)).le_opNorm _).trans (mul_le_of_le_one_left
      (norm_nonneg _) (chain_contract h))
  exact (b c.second.contract _).trans (b c.first.contract _)

theorem accuracy (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S) (hc : 34816*D X ≤ (S:ℝ)^4)
    {hd : 2 ≤ finrank ℂ (band hn .physical (twiceSpin S))}
    (f : Follows (embed hn .physical (twiceSpin S)) hm hd (initial X S) X ((S:ℝ)^530) δ)
    {w : Register hn S} (hw : PhaseClose w (target hn hm hd (initial X S) 1) e)
    (small : totalLoss X S e δ < 1) :
    1-2*totalLoss X S e δ ≤ ‖c.run w‖^2 ∧ c.run w ≠ 0 ∧
      pureDistance (target hn hm hd X 0) (unitVector (c.run w)) ≤ 2*totalLoss X S e δ := by
  obtain ⟨z,hz,l⟩ := hw
  have q := scheduled_output hX hS hN (table_works hn hm hX hS hN hc) f c.first c.second l small
  dsimp only at q
  rw [map_smul,map_smul,norm_smul,hz,one_mul,unitVector_phase hz,pureDistance_phase_right _ _ hz] at q
  exact ⟨q.1,fun k => q.2.1 (by rw [show chain c.Q _ _ = _ from k,smul_zero]),q.2.2⟩

end Candidate
end KSVacuum.Simulation
