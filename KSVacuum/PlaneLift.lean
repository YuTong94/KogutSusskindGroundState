import KSVacuum.ProductSobolev

/-!
# Uniform lifting in the scaled fine norm for two arbitrary patterns

The two Booleans select the longitudinal kernel or the nodal one
in each direction. This includes the temporal channel.
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

variable [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Repeats m N) (p : f.Repeats m N)

abbrev Plane (N : ℕ) := ZMod N → ZMod N → ℝ

def average (g f : AxisMap k) (a b : Bool) (N m : ℕ) : Plane N →ₗ[ℝ] Plane m :=
  tensor (g.read a N m) (f.read b N m)

def extend (g f : AxisMap k) (a b : Bool) (m N : ℕ) [NeZero m] : Plane m →ₗ[ℝ] Plane N :=
  tensor (g.write a m N) (f.write b m N)

def mass (u : Plane m) := ∑ i, ∑ j, u i j ^ 2

def energy (k : ℕ) (u : Plane N) :=
  ((k:ℝ)⁻¹)^2 * ∑ i, ∑ j, squareCost k u i j

include h in
theorem stable (a : Bool) : Stable (g.write a m N) k (40000000*k) :=
  fun u => h.estimate a u

include h p

theorem plane_inverse (a b : Bool) (u : Plane m) :
    average g f a b N m (extend g f a b m N u) = u :=
  tensor_inverse (h.inverse a) (p.inverse b) _

theorem plane_bound (a b : Bool) (u : Plane m) :
    energy k (extend g f a b m N u) ≤ 40000000^2 * mass u := by
  have t := (stable h a).product (stable p b) (by positivity) u
  unfold energy extend mass
  apply le_trans (mul_le_mul_of_nonneg_left t (sq_nonneg _))
  have q : (k:ℝ) ≠ 0 := by have := g.large; positivity
  exact le_of_eq (by field_simp)

end KSVacuum.Uneven
