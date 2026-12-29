import KSVacuum.MicroTransportCoefficients

/-!
# Scaled transport identities and vanishing of the leading coefficient at the origin
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}
variable {x : Input N M} {f g : Source N M}

theorem diagonal_tube (u : Short r) (X : State N M) :
    Tube r 0 X X := by
  refine interior_of_close ?_ u ?_
  · simpa only [sq,zero_mul] using
      (show Near r (actual X) (actual X) (uniform N M 0) from diagonal_near u X)
  simp only [sub_self,norm_zero,mul_zero,zero_pow (by norm_num : 2 ≠ 0),add_zero]
  exact div_pos u.pos (by norm_num)

theorem coeff_start (u : Short r) (X : State N M) :
    coeff r 0 (stateData X X 0) = 0 := by
  have h := diagonal_tube u X
  have b : Characteristic r (stateData X X 0) := h.characteristic
  have e := b.first_primitive ((first_real r).along h) 0
  rw [h.data_track,h.start,zero_mul] at e
  rw [coeff_zero,e]
  exact accum_init _

variable (h : Tube r s X Y)
include h

theorem Interior.first_equation :
    transportOp r 0 (coeff r 0) (stateData X Y s) = firstSource r (stateData X Y s) := by
  have k : Characteristic r (stateData X Y s) := h.characteristic
  have e : ((stateData X Y s).1,(stateData X Y s).1,(0:Weight N M)) = stateData X X 0 :=
    (stateData_diag X).symm
  rw [coeff_zero,k.initial_equation ((first_real r).along h),e,first_zero h.short,sub_zero]

theorem Interior.next_equation (j : ℕ) :
    transportOp r (j+1) (coeff r (j+1)) (stateData X Y s) =
      rowSource j (coeff r) (stateData X Y s) := by
  have k : Characteristic r (stateData X Y s) := h.characteristic
  have b : RealSource r (rowSource j (coeff (N := N) (M := M) r)) :=
    row_real j fun i _ => coeff_real r i
  rw [coeff_succ,k.next_equation (b.along h)]

end KSVacuum.Physical.MicroEuler
