import KSVacuum.MicroEulerConservation
import KSVacuum.MicroEulerSmooth

/-!
# Endpoint identity for the averaged kinetic and magnetic energies
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {A B C : RealField N M} {p w v : RealPath N M} {z : SpeedField N M}
  {m r : ℝ}

theorem total_constant (x : ℝ) : total (constantL ℝ x) = x := by
  change primitive (constantL ℝ x) 1 = x
  rw [primitive_constant,show ((1:I):ℝ) = 1 by rfl,one_smul]

theorem Solves.average (a : 0 ≤ m) (q : m ≤ 1/24)
    (d : Solves A B (realForce (uniform N M m)) p w)
    (b : ∀ t i, ‖p t i‖ = 1) :
    2 * total (kinetic w) - m * total (potential p) =
      2 * mass (w 1) - m * ambientPotential B := by
  have z : (2:ℝ) • kinetic w - m • potential p =
      constantL ℝ (2*mass (w 1) - m*ambientPotential B) := by
    apply ContinuousMap.ext
    intro t
    rw [_root_.sub_apply,_root_.smul_apply,_root_.smul_apply,
      kinetic_apply,potential_apply,constantL_apply,smul_eq_mul,smul_eq_mul]
    exact d.conserved a q b t
  have y := congrArg total z
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,total_constant] at y
  exact y

theorem Near.cost_identity (h : Near r A B (uniform N M m)) (u : Short r) (a : 0 ≤ m) :
    cost r m A B = 2 * mass (tangent r A B (uniform N M m) 1) +
      2*m*potentialAt r A (B,m) - m*ambientPotential B := by
  have e := h.solves.average a (h.small_mass u a) (h.sphere u)
  rw [cost,action_total]
  unfold potentialAt pathAt
  dsimp only
  linarith only [e]

end KSVacuum.Physical.MicroEuler
