import KSVacuum.RationalBandwidth
import KSVacuum.SelectionMachine
import KSVacuum.EndpointLCU

/-!
# Common endpoint implementation for every candidate parameter
-/

noncomputable section
namespace KSVacuum.Physical.Poly
open Measurement Measurement.Selection Simulation
attribute [local instance] Physical.complete
set_option maxRecDepth 8000

variable {N m n S p : ℕ} {hn : 0 < N} {hm : 1 < m} {x g ε : ℝ}

def shared (hn : 0 < N) (x : ℝ) (n : ℕ) :=
  LCU.localSum (Tensor.order hn n) (Tensor.small hn x n)

theorem shared_eq (hn : 0 < N) (hm : 1 < m) (x : ℝ) (n : ℕ) :
    shared hn x n = Tensor.endpoint hn hm x n := Tensor.expansion hn hm x n

namespace Endpoint

variable (f : Endpoint hn hm x g ε n) (e : Enclosure x)

def sharedSpectrum : Spectrum (Fin (Module.finrank ℂ (band hn .full n)))
    (shared hn x n).toLinearMap
    (Variational.first (energy (embed hn .full n) hm x 0)) (g/2) (e.bound N n) where
  basis := f.spectrum.basis
  energy := f.spectrum.energy
  o := f.spectrum.o
  eigen := by
    rw [shared_eq hn hm]
    exact f.spectrum.eigen
  bottom := f.spectrum.bottom
  gap := f.spectrum.gap
  bounds := (f.enlarged e).bounds

theorem rational_pos (e : Enclosure x) (N n : ℕ) : 0 < (e.bound N n : ℝ) :=
  zero_lt_one.trans_le ((bandwidth_one N n (e.pos.trans e.lower)).trans (e.upper_bound N n))

include f in
theorem clock_valid (S p : ℕ) :
    valid (Choice S) (shared hn x n) (e.bound N n) S p :=
  is_valid _ (f.sharedSpectrum e) (rational_pos e _ _) _ _

theorem shared_rank [Nonempty (Choice S)] {α : Type} [Fintype α]
    (w : Choice S → Mixed α (band hn .full n))
    (q : valid (Choice S) (shared hn x n) (e.bound N n) S p) :
    machine w q = ranked w (f.enlarged e) S p :=
  machine_eq w (f.sharedSpectrum e) (rational_pos e _ _) q

end Endpoint

end KSVacuum.Physical.Poly
