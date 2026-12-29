import KSVacuum.EllipticCoverEnergyFlowSeriesMajorant

/-!
# Exact identification of a cover cell with the integrated energy on its periodic images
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

open PeriodicGrid PeriodicGrid.Forms Fin.CommRing
variable {T M l : ℕ} {g f g' f' : AxisMap k} {j : Index} {v : Energy.Lattice}
  {B c α γ J K t : ℝ} {a : Fin 3} {x y τ : ℤ}
  {X Y : VectorField (Rect T N M) 2}
variable [NeZero T] [NeZero N] [NeZero M] [NeZero m] [NeZero l]
  (h : g.Repeats m N) (q : f.Repeats l M)
  (z : CompleteGrid g f c B α) (hc : 0 < c) (D : Responses g f c)
  (fam : Family g f m l N M c B α) (e : scale c ≤ B) (w : Rate B α)
  (U : Forms.Columns g f T m l N M c) (F : Data T m l)
variable (v : Energy.Lattice) (i : Fin 3) (t : ℝ)

include z hc fam e w

theorem Responses.periodic_energy :
    D.value v (prescribed F) = (∫ t in (0:ℝ)..1, quotientPower g f (U.lift F) v c t)/2 := by
  have h := D.value_limit z hc e w v (prescribed_bounded F)
  refine tendsto_nhds_unique h ?_
  simp only [energyAt]
  apply Tendsto.div_const
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => B * ((‖F‖ * (|sitePrice B α| * shell (α/2/2)))^2)) _ _ intervalIntegrable_const
  · exact Eventually.of_forall fun t _ => D.power_limit z hc fam U F v t
  · exact Eventually.of_forall fun J => (powerAt_cont ..).aestronglyMeasurable
  exact Eventually.of_forall fun J => Eventually.of_forall fun t ht =>
    D.trunc_power z hc e w F v t J (by rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le,ht.2⟩)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
