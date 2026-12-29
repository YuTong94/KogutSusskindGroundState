import KSVacuum.EllipticCoverEnergyFlowPlane

/-!
# Spatial projection of the curl and adjoint curl operators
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
variable (u : Signal (Rect T N M) 2)

omit [NeZero N] [NeZero M] [NeZero T]

theorem backward_x :
    view h q τ (grad k (-(rectFrame T N M).x) u) = rotate k 1 L (view h q τ u) := by
  apply periodic_inj
  rw [rotate_y,view_slice,rectFrame,back_x,← view_slice h q τ,periodic_back (by decide : (0:Fin 3) ≠ 2)]

theorem backward_y :
    view h q τ (grad k (-(rectFrame T N M).y) u) = -rotate k 0 L (view h q τ u) := by
  rw [rotate_x,neg_neg]
  apply periodic_inj
  rw [view_slice,rectFrame,back_y,← view_slice h q τ,periodic_back (by decide : (1:Fin 3) ≠ 2)]

omit [NeZero L] in
theorem sideways :
    view h q τ (magnetic (rectFrame T N M) k X) =
      difference k 0 L (view h q τ (X 1)) - difference k 1 L (view h q τ (X 0)) := by
  apply periodic_inj
  rw [view_slice,magnetic,slice_sub,rectFrame,grad_x,grad_y,← view_slice h q τ,← view_slice h q τ,
    periodic_diff (by decide : (0:Fin 3) ≠ 2),periodic_diff (by decide : (1:Fin 3) ≠ 2)]
  rfl

theorem plane_generator (c : ℝ) :
    observe h q τ (generator (rectFrame T N M) k c X) = planeMap k c (observe h q τ X) := by
  funext i
  change view h q τ (generator (rectFrame T N M) k c X i) = _
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [generator_x,map_smul,backward_y,neg_smul,smul_neg,neg_neg]
    rfl
  · rw [generator_y,map_smul,backward_x]
    rfl
  rw [generator_mag,sideways]
  rfl

theorem plane_evolves (c : ℝ) :
    Evolves (planeMap k c) (fun t => observe h q τ (inside (rectFrame T N M) k c t X)) :=
  (inside_deriv (rectFrame T N M) k c X).intertwine (observe h q τ)
    (fun U => plane_generator h q τ k U c)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
