import KSVacuum.WeakQuotientBlocks

/-!
# The fixed-output extension and the free kernel on the full space
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume

open scoped ENNReal

namespace Block.Data
variable {H I J X Y Z : Type} [Fintype H] [Fintype I] [Fintype J]
    [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
    (b : Data I J (H → ℝ) X Y Z) (d : ℕ) (hd : 0 < d)

/-- Forest gauge, with full parent field and prescribed residual slots. -/
def restore (y : Y) (z : Z) := (b.block d hd).symm (0,y,z)

theorem restore_block (y : Y) (z : Z) : b.block d hd (b.restore d hd y z) = (0,y,z) :=
  MeasurableEquiv.apply_symm_apply _ _

theorem restore_slots (y : Y) (z : Z) :
    b.forest (b.restore d hd y z) =
      let v := b.coarse.symm y
      let u := b.free.symm z + b.reference v
      (0,(Star.solve I d hd).symm (v - b.lower u),u) := by
  let v := b.coarse.symm y
  let u := b.free.symm z + b.reference v
  exact b.forest.apply_symm_apply
    (0,(Star.solve I d hd).symm (v - b.lower u),u)

variable [AddCommGroup Y]

def U (z : Z) := b.restore d hd 0 z

def L [AddCommGroup Z] (y : Y) := b.restore d hd y 0

theorem U_slots (q : b.coarse 0 = 0) (r : b.reference 0 = 0) (z : Z) :
    b.forest (b.U d hd z) =
      (0,(Star.solve I d hd).symm (-b.lower (b.free.symm z)),b.free.symm z) := by
  have t : b.coarse.symm 0 = 0 := b.coarse.symm_apply_eq.mpr q.symm
  simp only [U,restore_slots,t,r,add_zero,zero_sub]

end Block.Data

end KSVacuum.QuotientVolume
