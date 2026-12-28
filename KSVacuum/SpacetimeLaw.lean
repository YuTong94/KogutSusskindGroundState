import KSVacuum.TemporalDensity
import KSVacuum.RingExtension
import KSVacuum.UnpinnedHistory

/-!
# Periodic spacetime Haar law at the microscopic time step

Before marginalizing the temporal links each factor is the unrestricted
heat density evaluated on two successive spatial configurations, with
the later one transported back by the temporal links.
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


def factor (ht : 0 < t) (U V : Config N) (g : Gauge N) :=
  ENNReal.ofReal (step hN hm hx hu ht U V g)

def spacetime (ht : 0 < t) (n : ℕ) :=
  ((base (law N) n).prod (base (temporal N) n)).withDensity
    (extended (factor hN hm hx hu ht))

theorem spatial_marginal (ht : 0 < t) (hn : 2 ≤ n) :
    MeasurePreserving Prod.fst (spacetime hN hm hx hu ht n) ((Q).pathLaw ht n) :=
  integrate_aux (F := factor hN hm hx hu ht) (step_meas hN hm hx hu ht).ennreal_ofReal
    ((Q).transition ht) hn (step_lintegral hN hm hx hu ht)

theorem spacetime_mass (ht : 0 < t) (hn : 2 ≤ n) :
    (spacetime hN hm hx hu ht n).real Set.univ = (Q).spectrum.Z (n*t) := by
  rw [← Problem.path_mass _ ht (by omega : 0 < n),
    ← (spatial_marginal hN hm hx hu ht hn).map_eq,Measure.real,Measure.real,
    Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ]

end Projection
end KSVacuum.Physical
