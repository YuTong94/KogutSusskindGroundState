import KSVacuum.MicroBarrierData
import KSVacuum.MicroTransportBounds

/-!
# Insertion of the physical stationary solution and its four transported corrections
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open MicroEuler

variable {N M : ℕ} [NeZero N] [NeZero M] {r c S C : ℝ}

/-- The physical normalized short-time density, with all Haar factors. -/
def parametrix (r c a : ℝ) (A B : State N M) :=
  wkb a (fun s => MicroEuler.energy r s A) (profiles r A) c B

def physicalDrift := 2 * magneticConstant

theorem physicalDrift_nonneg : 0 ≤ physicalDrift :=
  mul_nonneg zero_le_two magneticConstant_nonneg

theorem physical_data (w : MicroEuler.Slab r S c) (h : 0 ≤ C) (A : State N M)
    (b : ∀ s ∈ Set.Ioc 0 c, ∀ Y ∈ balls A S, Coefficients (profiles r A) C s Y) :
    InteriorData A c S C physicalDrift spatialPotential
      (fun s => MicroEuler.energy r s A) (profiles r A) := by
  have p (s : ℝ) (hs : s ∈ Set.Ioc 0 c) (Y : State N M) (hy : Y ∈ balls A S) :=
    w.on_ball (s := s) ⟨hs.1.le,hs.2⟩ hy
  refine ⟨h,physicalDrift_nonneg,?_,?_,?_,?_,?_,b,w.datum A⟩
  · intro s hs Y hy
    exact SmoothAt.ambient_of_smooth (G := fun z : Point (SpatialEdge N M) =>
      MicroEuler.principal r z.1 (actual A) z.2) (energy_ambient (p s hs Y hy).toNear hs.1)
  · intro s hs Y hy j _
    exact SmoothAt.ambient_of_smooth (G := ambientProfile j (coeff r j) A)
      ((coeff_real r j).ambient (p s hs Y hy) j)
  · exact fun s hs Y hy => energy_transport (p s hs Y hy).toNear w.short hs.1
  · exact fun s hs Y hy => physical_transport (p s hs Y hy) hs.1
  exact fun s hs Y hy => energy_remainder (p s hs Y hy).toNear w.short hs.1

theorem parametrix_log (r c a : ℝ) (A B : State N M) :
    log (parametrix r c a A B) =
      normalization (SpatialEdge N M) a c - MicroEuler.energy r c A B/a +
        ∑ j ∈ range 4, a^j * profiles r A j c B := log_exp _

theorem parametrix_pos (r c a : ℝ) (A B : State N M) :
    0 < parametrix r c a A B := exp_pos _

end Barrier

end KSVacuum.Physical.PW.Micro
