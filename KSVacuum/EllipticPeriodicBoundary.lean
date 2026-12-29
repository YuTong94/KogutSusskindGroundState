import KSVacuum.EllipticPeriodicSlices

/-!
# The rectangular field and force estimates imply the weighted hypotheses on each square slice
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable {X Y : VectorField (Rect T N N) 2}

theorem cyclic_origin (k : ℕ) (d : Fin T) (z : Site N) :
    cyclic k (clock d,z) = (PlaneGrid N).d (0,0) z / k + timeDistance d := by
  change radius z.1.valMinAbs z.2.valMinAbs / k + ↑(clock d).valMinAbs.natAbs = _
  rw [clock_dist,rep_radius]
  rfl

theorem one_plane (k : ℕ) (α : ℝ) (d : Fin T) (i : Fin 3) :
    (∑ z : Site N, Energy.cellDensity k α (X i) (clock d,z)) ≤ fieldMass k α X := by
  refine le_trans ?_ (single_le_sum (f := fun a => ∑ v, Energy.cellDensity k α (X a) v)
    (fun _ _ => sum_nonneg (fun _ _ => by unfold Energy.cellDensity; positivity)) (mem_univ i))
  conv_rhs => rw [Fintype.sum_prod_type]
  exact single_le_sum (f := fun j => ∑ z, Energy.cellDensity k α (X i) (j,z))
    (fun _ _ => sum_nonneg fun _ _ => by unfold Energy.cellDensity; positivity) (mem_univ (clock d))

theorem plane_size (k : ℕ) (α : ℝ) (d : Fin T) (i : Fin 3) :
    exp (α * timeDistance d) * ‖scaleMap (profile k α (0,0)) (component i N (fields X d))‖ ≤
      √(fieldMass k (2*α) X) := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,← scaled_norm,mul_sum]
  refine le_trans ?_ (one_plane (X := X) k (2*α) d i)
  apply sum_le_sum
  intro z _
  rw [Energy.cellDensity,cyclic_origin,mul_pow,← mul_assoc,← mul_pow,← exp_add,← exp_natCast_mul]
  have j : 2 * (α * timeDistance d + profile k α (0,0) z) =
      2*α * ((PlaneGrid N).d (0,0) z / k + timeDistance d) := by unfold profile; ring
  push_cast
  rw [j]
  exact le_rfl

variable {A C : ℝ}

theorem plane_boundary (hk : 0 < k) (r : fieldMass k (2*α) X ≤ A)
    (w : ForceEstimate k c α C X) (v : 0 ≤ C) (d : Fin T) :
    Boundary (history k c X d) k α ((√A+C) * exp (-α * timeDistance d)) (0,0) := by
  have h₀ : exp (-α * timeDistance d) = (exp (α * timeDistance d))⁻¹ := by rw [neg_mul,exp_neg]
  constructor
  · intro i
    rw [h₀,← div_eq_mul_inv,le_div_iff₀' (exp_pos _)]
    exact (plane_size (X := X) k α d i).trans
      ((Real.sqrt_le_sqrt r).trans (le_add_of_nonneg_right v))
  intro i z
  change exp (profile k α (0,0) z) *
    ‖operator (rectFrame T N N) k c X i (clock d,z)‖ ≤ _
  rw [le_div_iff₀' (by positivity : 0 < (k:ℝ)),mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (w i (clock d,z)) (exp_pos _).le).trans ?_
  rw [cyclic_origin,mul_left_comm,← exp_add]
  have eq : profile k α (0,0) z + -α*((PlaneGrid N).d (0,0) z / k + timeDistance d) =
      -α*timeDistance d := by unfold profile; ring
  rw [eq]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (exp_pos _).le

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
