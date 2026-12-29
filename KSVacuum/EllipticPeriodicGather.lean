import KSVacuum.EllipticPeriodicWeight

/-!
# Translation sums commute with the actual radial and difference operators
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

variable (J : Finset (Site N))

def gather : Nodes N →ₗ[ℂ] Nodes N where
  toFun v := ∑ y ∈ J, shiftBy y v
  map_add' v u := by
    simp only [show ∀ y, shiftBy y (v+u) = shiftBy y v + shiftBy y u from fun _ => rfl,
      sum_add_distrib]
  map_smul' a v := by
    simp only [show ∀ y, shiftBy y (a • v) = a • shiftBy y v from fun _ => rfl,smul_sum]
    rfl

theorem gather_at (v : Nodes N) (x : Site N) : gather J v x = ∑ y ∈ J, v (x+y) := by
  change (∑ y ∈ J, shiftBy y v) x = _
  rw [coe_sum]
  rfl

theorem gather_norm (v : Nodes N) (k : ℕ) (R : ℝ) (x : Site N) :
    window (box k R x) (gather J v) ≤ ∑ y ∈ J, window (box k R (x+y)) v := by
  rw [← cut_norm]
  change ‖restrict (box k R x) (∑ y ∈ J, shiftBy y v)‖ ≤ _
  rw [map_sum]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun y _ => ?_))
  exact (cut_shift k R v x y).trans (cut_norm _ _)

theorem gather_shift (v : Nodes N) (z : Site N) :
    gather J (shiftBy z v) = shiftBy z (gather J v) := by
  apply PiLp.ext
  intro x
  rw [gather_at,shiftBy_at,gather_at]
  exact sum_congr rfl fun y _ => by rw [shiftBy_at,add_right_comm]

theorem gather_radial (k : ℕ) (F : ℝ → ℝ) (v : Nodes N) :
    radial k N F (gather J v) = gather J (radial k N F v) := by
  rw [convolution,convolution k F v,map_sum]
  simp only [map_smul,gather_shift]

theorem gather_diff (k : ℕ) (w : a ≠ 2) (v : Nodes N) :
    difference k a N (gather J v) = gather J (difference k a N v) := by
  apply PiLp.ext
  rintro ⟨x,y⟩
  rw [gather_at]
  fin_cases a
  · change (k:ℂ) * (gather J v (x+1,y)-gather J v (x,y)) =
      ∑ z ∈ J, (k:ℂ)*(v (x+z.1+1,y+z.2) - v (x+z.1,y+z.2))
    rw [gather_at,gather_at,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun z _ => by rw [add_right_comm x z.1 (1:ZMod N)]; rfl
  · change (k:ℂ) * (gather J v (x,y+1)-gather J v (x,y)) =
      ∑ z ∈ J, (k:ℂ)*(v (x+z.1,y+z.2+1) - v (x+z.1,y+z.2))
    rw [gather_at,gather_at,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun z _ => by rw [add_right_comm y z.2 (1:ZMod N)]; rfl
  exact (w rfl).elim

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
