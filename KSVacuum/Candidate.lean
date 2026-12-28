import KSVacuum.QuadratureSchedule
import KSVacuum.HopfNodes
import KSVacuum.TargetAccuracy
import KSVacuum.CodeSchedule

/-!
# Candidates with a single final validity test

The implementation keeps the entire grid register between pulses and
between ramps. Only the final block is read out. A candidate may use any
finite quadrature with the required accuracy. The explicit cube midpoints with local polar
correction supply the main witness. The moment rule is also available.
-/

noncomputable section
open Module
namespace KSVacuum.Simulation
open Physical Physical.Poly Physical.Ramp Quadrature
attribute [local instance] Physical.complete
set_option maxRecDepth 8000

variable {N m S : ℕ} {hn : 0 < N} {hm : 1 < m} {X e δ : ℝ}

abbrev Register (hn : 0 < N) (S : ℕ) := ↥(band hn .full (twiceSpin S))

abbrev Work (ι : Type) [Fintype ι] := EuclideanSpace ℂ ι

structure Candidate (hn : 0 < N) (hm : 1 < m) (X : ℝ) (S : ℕ) where
  ι : Type
  [finite : Fintype ι]
  J : Register hn S →ₗᵢ[ℂ] Work ι
  Z : ℝ → ℝ → Work ι →L[ℂ] Work ι
  nodes : Nodes hn hm X S J Z
  P : ℕ → Work ι →L[ℂ] Work ι
  Q : ℕ → Work ι →L[ℂ] Work ι
  first : Synthesis (codeRise hn X S J Z) P (steps S) (gateTolerance S)
  second : Synthesis (codeFall hn X S J Z) Q (steps S) (gateTolerance S)

namespace Candidate

def fromNodes {ι : Type} [Fintype ι] {J : Register hn S →ₗᵢ[ℂ] Work ι}
    {Z : ℝ → ℝ → Work ι →L[ℂ] Work ι} (d : Nodes hn hm X S J Z)
    (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S) : Candidate hn hm X S where
  ι := ι
  J := J
  Z := Z
  nodes := d
  P := codeRise hn X S J Z
  Q := codeFall hn X S J Z
  first := (d.first hX hS hN).code_exact _ _ (by unfold gateTolerance; positivity)
  second := (d.second hX hS hN).code_exact _ _ (by unfold gateTolerance; positivity)

def momentLists (hn : 0 < N) (hm : 1 < m) (hX : 0 < X) (hS : 2 ≤ S)
    (hN : N ≤ S) (hc : 34816*D X ≤ (S:ℝ)^4) : Candidate hn hm X S :=
  fromNodes (table_works hn hm hX hS hN hc) hX hS hN

def exactLists (hn : 0 < N) (hm : 1 < m) (hX : 0 < X) (hS : 2 ≤ S)
    (hN : N ≤ S) (hc : 34816*D X ≤ (S:ℝ)^4) : Candidate hn hm X S := by
  letI : NeZero S := ⟨by omega⟩
  exact fromNodes (Hopf.main_nodes hn hm hX hS hN hc) hX hS hN

variable (c : Candidate hn hm X S)
attribute [local instance] Candidate.finite

theorem ideal_unitary {ι : Type} [Fintype ι] {J : Register hn S →ₗᵢ[ℂ] Work ι}
    {Z : ℝ → ℝ → Work ι →L[ℂ] Work ι} (d : Nodes hn hm X S J Z)
    (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S) :
    chain (codeFall hn X S J Z) (steps S) * chain (codeRise hn X S J Z) (steps S)
      ∈ _root_.unitary (Work ι →L[ℂ] Work ι) :=
  (_root_.unitary _).mul_mem (chain_unitary fun _ hi => (d.second hX hS hN).code_unitary _ hi)
    (chain_unitary fun _ hi => (d.first hX hS hN).code_unitary _ hi)

def block := sandwich c.J (chain c.Q (steps S) * chain c.P (steps S))

def run (w : Register hn S) := c.block w

theorem block_contract : ‖c.block‖ ≤ 1 :=
  (sandwich_bound _ _).trans ((Adiabatic.prod_bound (chain_contract c.second.contract)
    (chain_contract c.first.contract)).trans_eq (one_mul _))

theorem contract (w : Register hn S) : ‖c.run w‖ ≤ ‖w‖ :=
  (c.block.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) c.block_contract)

theorem accuracy (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S)
    {hd : 2 ≤ finrank ℂ (band hn .physical (twiceSpin S))}
    (f : Follows (embed hn .physical (twiceSpin S)) hm hd (initial X S) X ((S:ℝ)^1000) δ)
    {w : Register hn S} (hw : PhaseClose w (target hn hm hd (initial X S) 1) e)
    (small : totalLoss X S e δ < 1) :
    1-2*totalLoss X S e δ ≤ ‖c.run w‖^2 ∧ c.run w ≠ 0 ∧
      pureDistance (target hn hm hd X 0) (unitVector (c.run w)) ≤ 2*totalLoss X S e δ := by
  obtain ⟨z,hz,l⟩ := hw
  have q := scheduled_code_output hX hS hN c.nodes f c.first c.second l small
  dsimp only at q
  rw [map_smul,norm_smul,hz,one_mul,unitVector_phase hz,pureDistance_phase_right _ _ hz] at q
  exact ⟨q.1,fun k => q.2.1 (by change z • c.run w = 0; rw [k,smul_zero]),q.2.2⟩

end Candidate
end KSVacuum.Simulation
