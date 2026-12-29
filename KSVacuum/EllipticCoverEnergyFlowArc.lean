import KSVacuum.EllipticCoverEnergyFlowObserve

/-!
# The Fourier slab has the same first-order evolution
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

open PeriodicGrid Fin.CommRing
variable {T M : ℕ} [NeZero N] [NeZero M] [NeZero L] [NeZero T]
  (h : N ∣ L) (q : M ∣ L) (τ : ℤ) (k : ℕ) {c : ℝ}
  (X : VectorField (Rect T N M) 2)
variable (c t : ℝ) (Q U : Slice L)

def onArc (k : ℕ) (c : ℝ) (Q U : Slice L) (t : ℝ) : TripleField L :=
  ![slabVelocity k c t 0 Q U,slabVelocity k c t 1 Q U,Elliptic.magnetic k c t Q U]

theorem curl_deriv :
    HasDerivAt (fun s => Elliptic.magnetic k c s Q U)
      (curl2 k (slabVelocity k c t 0 Q U) (slabVelocity k c t 1 Q U)) t := by
  have d := apply_deriv (magneticCurl k L) (path_deriv k c t Q U)
  simp_rw [path_curl] at d
  rw [← path_velocity,← path_velocity,curl2_diff]
  change HasDerivAt _ (magneticCurl k L (drift k c t Q U) -
    magneticCurl k L (G k 0 L (component 2 L Q.field))) _
  rw [curl_gradient,sub_zero]
  exact d

theorem onArc_evolves : Evolves (planeMap k c) (onArc k c Q U) := by
  intro t
  apply hasDerivAt_pi.mpr
  intro i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · exact slabVelocity_deriv k c t 0 Q U
  · exact slabVelocity_deriv k c t 1 Q U
  exact curl_deriv k c t Q U

theorem onArc_zero :
    onArc k c Q U 0 2 = magneticCurl k L Q.field := by
  change Elliptic.magnetic k c 0 Q U = _
  rw [← path_curl,path_zero]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
