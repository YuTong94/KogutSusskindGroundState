import KSVacuum.EllipticCoverEnergyFlowBudget

/-!
# Draft (19) for boundary data of every square-summable cover path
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
variable (g f : AxisMap k) (τ x y : ℤ) (X : Fields₂) (c t : ℝ)
variable {c} (q : Testable g f) (hc : 0 < c) (e : scale c ≤ B)
include q hc e

theorem horizontal_bound :
    ‖horizontal (coarse g f X) τ x y‖^2 ≤ 8192*B * patchEnergy g f τ x y X c := by
  rw [flux_zero g f τ x y X c,left_trace (flux_deriv g f τ x y X c) (circulation_cont ..)]
  apply patch_trace (F := fun t => (t-1) • circulation g f τ x y X c t + flux g f τ x y X c t)
    _ _ _ _ _ _ _ (((continuous_id.sub continuous_const).smul
    (circulation_cont ..)).add (flux_cont ..))
  intro u hu
  rw [patchPower_eq]
  apply trace_algebra hc e (norm_nonneg _)
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply add_le_add
  · have s : |u-1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) s).trans (circulation_bound g f τ x y X c u q)
  exact reading_bound g f τ x y true true _ x y (by omega) (by omega) q

theorem vertical_bound (hi : a ≠ 2) :
    ‖vertical (coarse g f X) a τ x y‖^2 ≤ 8192*B * patchEnergy g f τ x y X c := by
  rw [line_integral g f τ x y X hc hi]
  apply patch_trace _ _ _ _ _ _ _ (line_cont ..)
  intro u _
  rw [patchPower_eq]
  apply trace_algebra hc e (norm_nonneg _)
  have h : ‖line g f τ x y X c a u‖ ≤ 16 * tight g f τ x y X c u a :=
    reading_bound g f τ x y _ _ _ x y (by omega) (by omega) q
  have b := tight_nonneg g f τ x y X c u
  rcases show a = 0 ∨ a = 1 by omega with rfl|rfl <;>
    linarith only [b 0,b 1,b 2,h]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
