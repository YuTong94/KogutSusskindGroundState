import KSVacuum.CoverKernelShortSum
import KSVacuum.CoverKernelSums

/-!
# Exact lift of the logarithm of the forest Jacobian
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Physical
open KSVacuum.Haar KSVacuum.Haar.Forest KSVacuum.Haar.Forest.Rect
open TreeChart TreeChart.Series
open KSVacuum.Uneven.Slab.Elliptic.Exhaustion
open Energy (Lattice)
open Sheets
variable {N M T k d r : ℕ} {α C D R : ℝ}

variable {n m l : ℕ} (P : Mesh k N M T n m l)

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

open Filter Topology
open KSVacuum.Atlas.ArrayChart
variable (w : Mesh.Window k) (V : Edge n m l → GroupQ) {u : P.Scalar → ℝ}

def volumeTower : Tower P.Scalar := fun r y =>
  densityTower P (fun j : P.Star => j.val)
    (fun j V u => Jets.starLog w (P.parameters j V (P.bundle u))) V r y +
  densityTower P P.address (fun j _ u => Jets.singleLog (P.bundle u j)) V r y

def volumeBudget (k : ℕ) (α C : ℝ) :=
  densityCost k α (Mesh.logCost k 2 C) (Hessian.price 8 (2*α) 3) +
    densityCost k α ((2:ℕ).factorial*C) (3*Mesh.cellCost k α)

theorem volume_realized (q : Jets.Bounds w 2 C) (b : Rect.Curvature V w.parent)
    (e : ‖u‖ ≤ w.core) (a : 0 < α) :
    Realized (Sheets.grid P.location) α (volumeBudget k α C) u
      (P.logVolume w V) (volumeTower P w V) := by
  have c : 0 ≤ C := zero_le_one.trans q.log.large
  have o : 0 ≤ Hessian.price 8 (2*α) 3 :=
    Hessian.price_nonneg (by norm_num) (by positivity) _
  have t := Jets.parameter_nonneg k (Jets.prefactor_pos 2 C).le
  have x := density_realized P (fun j : P.Star => j.val)
    (fun j V u => Jets.starLog w (P.parameters j V (P.bundle u)))
    (P.star_short q) a b e (by unfold Mesh.logCost; positivity) o (P.star_sum a)
  have y := density_realized P P.address (fun j _ u => Jets.singleLog (P.bundle u j))
    (P.single_short q) a b e (by positivity) (by unfold Mesh.cellCost; positivity) (P.free_sum a)
  apply (x.add y).germ
  have z : ∀ᶠ y in 𝓝 u, P.bundle y ∈ coords w.free P.Residual :=
    P.bundle.continuous.continuousAt ((coords_open _ _).mem_nhds (P.in_cube w e))
  exact z.mono fun _ l => P.volume_eq b l

end Physical

end KSVacuum.Hessian.Cover
