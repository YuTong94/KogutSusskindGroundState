import KSVacuum.EllipticCoverEnergyFlowEndpoints

/-!
# The cover trajectory reaches the next retained plane in the absolutely summable class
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

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq H]
  (P : G →+ H) (e : Frame G) (k : ℕ) {c : ℝ} (X : VectorField G 1)

theorem fold_integral (hc : 0 < c) (t : ℝ) (i : Fin 3) :
    fold P (integral e k c t X i) = integral (Energy.image P e) k c t (descend P X) i := by
  rw [integral,← (fold P).intervalIntegral_comp_comm ((continuous_component e k c X i).intervalIntegrable _ _)]
  unfold integral
  refine intervalIntegral.integral_congr fun u _ => ?_
  exact congrFun (descend_inside P e k X hc u) i

theorem fold_trajectory (hc : 0 < c) (t : ℝ) (i : Fin 3) :
    fold P (trajectory e k c t X i) = trajectory (Energy.image P e) k c t (descend P X) i := by
  by_cases h : i = 2
  · subst i
    simp only [trajectory,ite_true]
    rfl
  simp only [trajectory,ite_eq_right h,map_add,map_smul,fold_grad,fold_integral P e k X hc]
  have b : P (direction e i) = direction (Energy.image P e) i := by
    unfold direction
    split <;> rfl
  rw [b]
  rfl

open PeriodicGrid Fin.CommRing

theorem end_square [NeZero N] (hc : 0 < c) (Z : Absolute) {i : Fin 3} (hi : i ≠ 2)
    (z : Energy.Lattice) :
    square N (trajectory axes k c 1 Z i) z = square N (move axes.time (Z i)) z := by
  obtain ⟨τ,x,y⟩ := z
  let Y := descend (Energy.quotient N N N) Z
  have b := view_end (dvd_refl N) (dvd_refl N) τ k Y hi hc
  have u := congrFun (congrFun (congrArg Walk.periodic b) x) y
  rw [view_slice,view_slice] at u
  rw [square,square,fold_trajectory _ _ _ _ hc,fold_move]
  exact u

theorem end_absolute (hc : 0 < c) (Z : Absolute) {i : Fin 3} (hi : i ≠ 2) :
    trajectory axes k c 1 Z i = move axes.time (Z i) := by
  apply lp.ext
  funext z
  refine tendsto_nhds_unique (square_limit (trajectory axes k c 1 Z i) z)
    ((square_limit (move axes.time (Z i)) z).congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N hn
  let : NeZero N := ⟨by omega⟩
  exact (end_square k hc Z hi z).symm

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
