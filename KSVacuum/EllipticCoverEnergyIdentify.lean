import KSVacuum.EllipticCoverEnergyMatch

/-!
# The complete cover operator equals the component formula, with the factor one over c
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

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}
variable (P : Lattice →+ G) (X : VectorField G p) (k : ℕ) (hc : 0 < c)
include hc

theorem num_x (t : ℤ) :
    slice P (numerator (image P axes) k c X 0) t = tangential k c (inflate P X) t 0 := by
  change slice P (move (-(image P axes).time) (electricX (image P axes) k X) - electricX (image P axes) k X -
    grad k (-(image P axes).y) (panel (image P axes) k c (magnetic (image P axes) k X))) t = _
  rw [slice_sub,slice_sub,time_minus,x_slice,x_slice,back_y,stress_slice P _ _ _ hc]
  simp [tangential,spin,sub_eq_add_neg]

theorem num_y (t : ℤ) :
    slice P (numerator (image P axes) k c X 1) t = tangential k c (inflate P X) t 1 := by
  change slice P (move (-(image P axes).time) (electricY (image P axes) k X) - electricY (image P axes) k X +
    grad k (-(image P axes).x) (panel (image P axes) k c (magnetic (image P axes) k X))) t = _
  rw [slice_add,slice_sub,time_minus,y_slice,y_slice,back_x,stress_slice P _ _ _ hc]
  rfl

omit hc in
theorem num_t (t : ℤ) :
    slice P (numerator (image P axes) k c X 2) t = -normal k (inflate P X) t := by
  change slice P (-(grad k (-(image P axes).x) (electricX (image P axes) k X) +
    grad k (-(image P axes).y) (electricY (image P axes) k X))) t = _
  rw [slice_neg,slice_add,back_x,back_y,x_slice,y_slice]
  rfl

theorem inflated_operator : inflate P (operator (image P axes) k c X) = elastic k c (inflate P X) := by
  funext ⟨t,i,x,y⟩
  change (c:ℂ)⁻¹ * slice P (numerator (image P axes) k c X i) t x y = _
  rw [elastic,div_eq_inv_mul]
  fin_cases i
  · exact congrArg (fun U : PlaneC => (c:ℂ)⁻¹ * U x y) (num_x P X k hc t)
  · exact congrArg (fun U : PlaneC => (c:ℂ)⁻¹ * U x y) (num_y P X k hc t)
  exact congrArg (fun U : PlaneC => (c:ℂ)⁻¹ * U x y) (num_t P X k t)

omit hc in
theorem flat_operator (X : VectorField Lattice p) (k : ℕ) (hc : 0 < c) :
    flat (operator axes k c X) = elastic k c (flat X) :=
  inflated_operator (AddMonoidHom.id Lattice) X k hc

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
