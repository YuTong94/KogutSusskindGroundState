import KSVacuum.MicroBridge

/-!
# Exact projection from all microscopic time steps to arbitrary retained planes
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


abbrev Fine (N n k : ℕ) :=
  Paths (Config N) n × Paths (Micro (Config N) (Gauge N) k) n

def fineLaw (n k : ℕ) : Measure (Fine N n k) :=
  ((base (law N) n).prod (base (microLaw (law N) (temporal N) k) n)).withDensity
    (extended (micro (A ht) k))

theorem fine_marginal (hn : 2 ≤ n) (k : ℕ) :
    MeasurePreserving Prod.fst (fineLaw hN hm hx hu ht n k)
      ((Q).pathLaw (duration_pos ht k) n) := by
  have m : Measurable (fun z : (Config N × Config N) × Gauge N =>
      A ht z.1.1 z.1.2 z.2) := (step_meas hN hm hx hu ht).ennreal_ofReal
  refine integrate_aux (micro_meas m k) ((Q).transition (duration_pos ht k)) hn ?_
  have b : ∀ᵐ z ∂(law N).prod (law N), (Q).heatFactor (duration_pos ht k) z.1 z.2 =
      B (A ht) k z.1 z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      ((Q).heatFactor_meas (duration_pos ht k))
      (bridge_meas (law N) (temporal N) m k))).mpr (coarse_step hN hm hx hu ht k)
  exact b

theorem fine_mass (hn : 2 ≤ n) (k : ℕ) :
    (fineLaw hN hm hx hu ht n k).real Set.univ = (Q).spectrum.Z (n * duration k t) := by
  rw [← Problem.path_mass _ (duration_pos ht k) (by omega : 0 < n),
    ← (fine_marginal hN hm hx hu ht hn k).map_eq,Measure.real,Measure.real,
    Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ]

theorem fine_finite (hn : 2 ≤ n) (k : ℕ) :
    IsFiniteMeasure (fineLaw hN hm hx hu ht n k) := by
  constructor
  have e := (fine_marginal hN hm hx hu ht hn k).map_eq
  have b := measure_lt_top ((Q).pathLaw (duration_pos ht k) n) Set.univ
  rw [← e,Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at b
  exact b

end Projection
end KSVacuum.Physical
