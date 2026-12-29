import KSVacuum.EllipticCoverEnergyFlowDependence

/-!
# The infinite interpolant joins the prescribed endpoints for all square-summable fields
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

abbrev Fields₂ := VectorField Energy.Lattice 2

def restrictTo (X : Fields₂) (S : Finset Energy.Lattice) : Absolute :=
  fun i => ∑ z ∈ S, lp.single 1 z (X i z)

def inclusion (X : Absolute) := descend (AddMonoidHom.id Energy.Lattice) X

theorem included_limit (X : Fields₂) :
    Tendsto (fun S => inclusion (restrictTo X S)) atTop (𝓝 X) := by
  rw [tendsto_pi_nhds]
  intro i
  refine (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (X i)).congr' ?_
  filter_upwards with S
  change (∑ z ∈ S, lp.single 2 z (X i z)) = fold (AddMonoidHom.id Energy.Lattice)
    (∑ z ∈ S, lp.single 1 z (X i z))
  rw [map_sum]
  refine sum_congr rfl fun z _ => ?_
  apply lp.ext
  funext v
  rw [fold_id,lp.single_apply,lp.single_apply]

variable {c : ℝ} {i : Fin 3}

theorem end_included (k : ℕ) (hc : 0 < c) (Z : Absolute) (hi : i ≠ 2) :
    trajectory axes k c 1 (inclusion Z) i = move axes.time (inclusion Z i) := by
  have h := congrArg (fold (AddMonoidHom.id Energy.Lattice)) (end_absolute k hc Z hi)
  rw [fold_trajectory _ _ _ _ hc,fold_move] at h
  exact h

theorem end_hilbert (k : ℕ) (hc : 0 < c) (X : Fields₂) (hi : i ≠ 2) :
    trajectory axes k c 1 X i = move axes.time (X i) := by
  have u := included_limit X
  have v := (trajectory_cont axes k c 1 (p := 2) i).continuousAt.tendsto.comp u
  exact tendsto_nhds_unique v (((move axes.time).continuous.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp u i)).congr (fun _ => (end_included k hc _ hi).symm))

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
