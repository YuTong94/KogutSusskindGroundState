import KSVacuum.EllipticCoverEnergyFlowSensor

/-!
# Signed spatial and temporal link sums on the cover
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

open PeriodicGrid.Forms
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)] {r : ℕ}
  (g f : AxisMap r) (x y τ : ℤ) (a b₀ : Bool) (U : Signal Energy.Lattice p)
  {R : ℝ} (s : Level k r R) (c t : ℝ) (X : VectorField Energy.Lattice p)

def side (g f : AxisMap r) (k : ℕ) (c t : ℝ) (X : VectorField Energy.Lattice p)
    (i : Fin 3) (τ : ℤ) : PlaneC :=
  fun x y => reading g f (decide (i=0)) (decide (i=1)) x y τ (trajectory axes k c t X i)

def upright (g f : AxisMap r) (X : VectorField Energy.Lattice p) (τ : ℤ) : PlaneC :=
  fun x y => reading g f false false x y τ (X 2)

def spatialAngle (g f : AxisMap r) (k : ℕ) (c t : ℝ) (X : VectorField Energy.Lattice p)
    (x y τ : ℤ) :=
  turn x y (side g f k c t X 0 τ) (side g f k c t X 1 τ)

def temporalAngle (g f : AxisMap r) (k : ℕ) (c R t : ℝ) (X : VectorField Energy.Lattice p)
    (i : Fin 3) (x y τ : ℤ) :=
  side g f k c (t+R) X i τ x y - side g f k c t X i τ x y - jump i x y (upright g f X τ)

include s

theorem grad_scale (v : Energy.Lattice) :
    grad r v U = (R:ℂ) • grad k v U := by
  have u : (r:ℂ) = (R:ℂ) * k := by rw [mul_comm]; exact_mod_cast s.units.symm
  rw [grad,grad,u,mul_smul]

theorem space_angle :
    spatialAngle g f k c t X x y τ = spatialRead g f k c R t X x y 0 0 τ := by
  let V := trajectory axes k c t X
  have a : magnetic axes r V = (R:ℂ) • magnetic axes k V := by
    rw [magnetic,magnetic,grad_scale _ s,grad_scale _ s,smul_sub]
  have b := congrArg (reading g f true true x y τ) a
  conv_lhs at b => rw [magnetic,map_sub,reading_x,reading_y]
  conv_rhs at b => rw [map_smul,smul_eq_mul,trajectory_curl,reading_scan]
  exact b

theorem time_gradient {i : Fin 3} (hi : i ≠ 2) :
    (R:ℂ) * reading g f (decide (i=0)) (decide (i=1)) x y τ (grad k (direction axes i) (X 2)) =
      jump i x y (upright g f X τ) := by
  rw [← smul_eq_mul,← map_smul,← grad_scale _ s]
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact reading_x g f x y τ false (X 2)
  exact reading_y g f x y τ false (X 2)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
