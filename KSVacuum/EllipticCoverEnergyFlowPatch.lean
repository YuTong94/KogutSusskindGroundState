import KSVacuum.EllipticCoverEnergyFlowPaths
import KSVacuum.EllipticPeriodicFormUniform

/-!
# Finite spatial windows and projected curvature norms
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

def Small (k : ℕ) (S : Finset Point) := ∀ z ∈ S, radius z.1 z.2 ≤ (k:ℝ)*4

def Fits (k N : ℕ) [NeZero N] (S : Finset Point) :=
  Set.InjOn (reduce N) S ∧ S.image (reduce N) ⊆ box k 4 0

theorem eventually_fits (h : Small k S) : ∀ᶠ d in atTop, Fits k (width d) S := by
  have p : ∀ᶠ d in atTop, ∀ z ∈ S, reduce (width d) z ∈ box k 4 0 := by
    apply (eventually_all_finite S.finite_toSet).mpr
    intro z a
    filter_upwards [wide z.1,wide z.2] with d i j
    exact mem_box.mpr ((plane_distance i j).trans_le (h z a))
  filter_upwards [p,reduce_inj S] with d a b
  exact ⟨b,image_subset_iff.mpr a⟩

theorem Fits.norm [NeZero N] (h : Fits k N S) (z : Site N)
    (F : Nodes N) {P : ℝ} (l : ‖cut (box k 4 z) F‖ ≤ P) :
    ∑ u ∈ S, ‖F (reduce N u + z)‖^2 ≤ P^2 := by
  have a : ‖cut (box k 4 0) (shiftBy z F)‖ ≤ P := by
    rwa [cut_shift,zero_add]
  have b := pow_le_pow_left₀ (norm_nonneg _) a 2
  rw [cut_norm,window,sq_sqrt (by positivity)] at b
  have e := (sum_le_sum_of_subset_of_nonneg (f := fun y => ‖shiftBy z F y‖^2)
    h.2 (fun i _ _ => sq_nonneg _)).trans b
  rwa [sum_image h.1] at e

theorem arc_cut [NeZero N] {Z : Finset (Site N)} {Q U : Slice N} {P : ℝ}
    (l : Curvature k c Z Q U P) (h : t ∈ Set.Icc (0:ℝ) 1) (a : Fin 3) :
    ‖cut Z (onArc k c Q U t a)‖ ≤ P := by
  rcases show a = 0 ∨ a = 1 ∨ a = 2 by omega with rfl|rfl|rfl
  · exact l.elec t h _ (by decide)
  · exact l.elec t h _ (by decide)
  exact l.mag t h

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
