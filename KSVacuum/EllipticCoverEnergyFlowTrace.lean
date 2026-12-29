import KSVacuum.EllipticCoverEnergyFlowFinal

/-!
# The right-hand trace for all square-summable fields on the cover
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

variable {c : ℝ} (k : ℕ)

theorem terminal_square [NeZero N] (hc : 0 < c) (Z : Absolute) (i : Fin 3)
    (z : Energy.Lattice) :
    square N (inside axes k c 1 Z i) z = square N (terminal axes k c Z i) z := by
  obtain ⟨τ,x,y⟩ := z
  let P := Energy.quotient N N N
  let Y := descend P Z
  have b := congrFun (plane_terminal_eq (dvd_refl N) (dvd_refl N) τ k Y hc) i
  have u := congrFun (congrFun (congrArg Walk.periodic b) x) y
  change Walk.periodic (view (dvd_refl N) (dvd_refl N) τ (inside (rectFrame N N N) k c 1 Y i)) x y =
    Walk.periodic (view (dvd_refl N) (dvd_refl N) τ (terminal (rectFrame N N N) k c Y i)) x y at u
  rw [view_slice,view_slice] at u
  change descend P (inside axes k c 1 Z) i (τ,x,y) = descend P (terminal axes k c Z) i (τ,x,y)
  rw [descend_inside P _ _ _ hc,descend_terminal P _ _ _ hc]
  exact u

theorem terminal_absolute (hc : 0 < c) (Z : Absolute) :
    inside axes k c 1 Z = terminal axes k c Z := by
  funext i
  apply lp.ext
  funext z
  refine tendsto_nhds_unique (square_limit (inside axes k c 1 Z i) z)
    ((square_limit (terminal axes k c Z i) z).congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N hn
  let : NeZero N := ⟨by omega⟩
  exact (terminal_square k hc Z i z).symm

theorem terminal_included (hc : 0 < c) (Z : Absolute) :
    inside axes k c 1 (inclusion Z) = terminal axes k c (inclusion Z) := by
  have u := congrArg (descend (AddMonoidHom.id Energy.Lattice)) (terminal_absolute k hc Z)
  rw [descend_inside _ _ _ _ hc,descend_terminal _ _ _ _ hc] at u
  exact u

theorem terminal_cont (c : ℝ) : Continuous (terminal (p := 2) axes k c) := by
  have h : Continuous (magnetic (p := 2) axes k) := by unfold magnetic grad; fun_prop
  have z : Continuous (finalPlate (p := 2) axes k c) := by unfold finalPlate; fun_prop
  apply continuous_pi
  intro i
  fin_cases i <;> simp [terminal,electricX,electricY,grad] <;> fun_prop

theorem terminal_hilbert (hc : 0 < c) (X : Fields₂) :
    inside axes k c 1 X = terminal axes k c X := by
  have v : Continuous (inside (p := 2) axes k c 1) :=
    (propagation axes k c 1).continuous.comp (initial_cont axes k c)
  have u := included_limit X
  exact tendsto_nhds_unique (v.continuousAt.tendsto.comp u)
    (((terminal_cont k c).continuousAt.tendsto.comp u).congr (fun _ => (terminal_included k hc _).symm))

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
