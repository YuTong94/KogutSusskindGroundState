import KSVacuum.EllipticCoverWalkUnique

/-!
# Pointwise periodization of the massive inverse on every square torus
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

namespace Walk
variable {a c H : ℝ} {x y : ℤ} {U V : PlaneC}

def periodic (V : Nodes N) : PlaneC := fun x y => V (x,y)

variable [NeZero N]

theorem periodic_bound (V : Nodes N) : Bounded (periodic V) ‖V‖ :=
  fun x y => PiLp.norm_apply_le V (x,y)

theorem discrete (ha : 0 < a) (k : ℕ) (V : Nodes N) (x y : ℤ) :
    let U := periodic (massiveInv k N a V)
    (denom k a:ℂ) * U x y - 4*(k:ℂ)^2 * step U x y = periodic V x y := by
  have e₀ := equation ha k V ((x,y) : Site N)
  simp only [lap,diff2,east,north,Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_zero] at e₀
  dsimp only [periodic,denom,step]
  push_cast
  linear_combination e₀

theorem on_torus (ha : 0 < a) (k : ℕ) (V : Nodes N) :
    Equation k a (periodic V) (periodic (massiveInv k N a V)) := by
  have e : (denom k a:ℂ) ≠ 0 := by exact_mod_cast (denom_pos k ha).ne'
  funext x y
  have t := discrete ha k V x y
  dsimp only at t
  rw [ratio,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  field_simp
  linear_combination t

theorem periodic_result (ha : 0 < a) (k : ℕ) (V : Nodes N) :
    resolvent k a (periodic V) = periodic (massiveInv k N a V) :=
  unique ha (on_torus ha k V) (periodic_bound _) (periodic_bound _)

end Walk

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
