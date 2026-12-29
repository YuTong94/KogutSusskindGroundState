import KSVacuum.WeakTerminalVolume
import KSVacuum.WeakTerminalAverage

/-!
# The averaged physical action on the independent angular variables
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

theorem rotations_meas : Measurable (rotations hl (n := n)) := by
  refine Measurable.of_eval fun i => ?_
  exact Atlas.continuous_rotate.measurable.comp
    ((measurable_pi_apply i).comp (triples_law hl).measurable)

theorem edge_meas (Ω : GroupQ) : Measurable (edge hl Ω (n := n)) := by
  have m : Measurable (fun z : Space hl (Fin n) => (Ω,rotations hl z)) :=
    measurable_const.prodMk (rotations_meas hl)
  exact (assemble_cont hl (n := n)).measurable.comp m

variable {x J : ℝ} (D : RestrictedAction (Bond L n) x J)

def actionOn (Ω : GroupQ) (z : Space hl (Fin n)) :=
  -log (averaged hl D (edge hl Ω z))

theorem actionOn_meas (Ω : GroupQ) : Measurable (actionOn hl D Ω) :=
  ((averaged_meas hl D).comp (edge_meas hl Ω)).log.neg

theorem actionOn_bound (fg : ∀ U g, act hl U g ∈ D.good ↔ U ∈ D.good)
    {S : Terminal L n → ℝ} {E : ℝ}
    (fe : ∀ U ∈ D.good, ∀ g, |D.action (act hl U g) - S U| ≤ E)
    (Ω : GroupQ) (z : Space hl (Fin n)) (h : edge hl Ω z ∈ D.good) :
    |actionOn hl D Ω z - S (edge hl Ω z)| ≤ E :=
  averaged_bound hl D fg fe _ h

end KSVacuum.Weak.TerminalChart
