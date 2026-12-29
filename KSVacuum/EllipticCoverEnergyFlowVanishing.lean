import KSVacuum.EllipticCoverEnergyFlowIncident

/-!
# The half-open cover matrix kills every finite potential difference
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
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}
open PeriodicGrid.Forms
variable {S : Finset Point} {v : Energy.Lattice} {U : Coeff}
variable (z : CompleteGrid g f c B α) (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α)
    (D : Responses g f c) (v : Energy.Lattice)
variable (J : Finset Index) (F : Coeff)
variable (W : Energy.Lattice → ℂ) (I : Finset Energy.Lattice)

include hc in
theorem action_inside (h : Energy.action axes k c X = 0) (t : ℝ) :
    inside axes k c t X = 0 := by
  obtain ⟨u,b,m⟩ := vanishing axes k hc X h.le
  have q : EqualFaces axes k X (0 : Fields₂) := by
    rw [EqualFaces,u,b,m]
    simp [electricX,electricY,magnetic,grad]
  exact (same_inside c t q).trans (map_zero (insideMap k c t))

include hc z in
theorem Responses.gradient_samples (t : ℝ) :
    combine (incident I) (D.curve v) (gradient (cutoff I W)) t = 0 := by
  rw [← D.sample_sum]
  funext i
  simp only [samples,← D.inside_eq z hc _ _ (D.exact_lift hc W I),action_inside hc (exact_zero ..),
    Pi.zero_apply,map_zero]

include hc z in
theorem Responses.gradient_finite (i : Index) :
    ∑ j ∈ incident I, gradient (cutoff I W) j * D.matrix v i j = 0 := by
  change ∑ j ∈ incident I, gradient (cutoff I W) j *
    integralPair c (D.curve v i) (D.curve v j) = 0
  rw [← integralPair_sum _ _ _ _ (D.cont v) (D.cont v i)]
  simp [integralPair,D.gradient_samples z hc,density]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
