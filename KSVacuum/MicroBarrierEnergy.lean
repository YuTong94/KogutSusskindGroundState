import KSVacuum.MicroBarrierAmbient
import KSVacuum.MicroBarrierGerm
import KSVacuum.MicroEulerHamilton

/-!
# Local smoothness of the physical Hamilton–Jacobi energy on the product group
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open scoped ContDiff
open MicroEuler

variable {N M : ℕ} [NeZero N] [NeZero M] {X Y : State N M}
  {r s l c : ℝ} {D : Set (State N M)}

theorem energy_ambient (h : MicroEuler.Near r (actual X) (actual Y) (MicroEuler.uniform N M (s^2)))
    (hs : 0 < s) :
    ContDiffAt ℝ ∞ (fun z : Point (SpatialEdge N M) =>
      MicroEuler.principal r z.1 (actual X) z.2) (s,actual Y) := by
  have d : ContDiffAt ℝ ∞ (fun z : Point (SpatialEdge N M) => (z.2,z.1^2)) (s,actual Y) :=
    contDiffAt_snd.prodMk (contDiffAt_fst.pow 2)
  have v := (h.cost_smooth.of_le (by simp : (∞:ℕ∞ω) ≤ ω)).comp (s,actual Y) d
  exact v.div contDiffAt_fst hs.ne'

theorem energy_smooth (hl : 0 < l)
    (h : ∀ s ∈ Set.Icc l c, ∀ Y ∈ D, MicroEuler.Near r (actual X) (actual Y) (MicroEuler.uniform N M (s^2))) :
    Smooth l c D (fun s => MicroEuler.energy r s X) :=
  Smooth.ambient (fun z : Point (SpatialEdge N M) => MicroEuler.principal r z.1 (actual X) z.2)
    fun _ hs _ hy => energy_ambient (h _ hs _ hy) (hl.trans_le hs.1)

theorem energy_transport (h : MicroEuler.Near r (actual X) (actual Y) (MicroEuler.uniform N M (s^2)))
    (u : MicroEuler.Short r) (hs : 0 < s) :
    speed (fun t => MicroEuler.energy r t X) s Y +
      1/2 * pairing (MicroEuler.energy r s X) (MicroEuler.energy r s X) Y = spatialPotential Y :=
  hamilton_jacobi h u hs

end Barrier

end KSVacuum.Physical.PW.Micro
