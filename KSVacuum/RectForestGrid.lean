import KSVacuum.RectForestLabels
import KSVacuum.QuaternionHaar

/-!
# Actual unequal spatial subdivisions with uniform temporal pitch
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}

theorem clockGrid (k l : ℕ) (hk : 0 < k) (hl : 0 < l) : KSVacuum.Grid (k*l) l :=
  ⟨hl,Nat.le_mul_of_pos_left l hk⟩

theorem clock_pitch (hk : 0 < k) (hl : 0 < l) :
    (clockGrid k l hk hl).pitch = k := Nat.mul_div_cancel _ hl

def slab (g : KSVacuum.Grid N n) (h : g.pitch = k) (hk : 100 ≤ k)
    (e : 2 ∣ n) (hl : 0 < l) (q : 2 ∣ l) : Mesh k N N (k*l) n n l :=
  let a := ofGrid g h e hk
  let p := show 0 < k by omega
  ⟨a,a,ofGrid (clockGrid k l p hl) (clock_pitch p hl) q hk⟩

variable (g : KSVacuum.Grid N n) (h : g.pitch = k) (hk : 100 ≤ k)
    (e : 2 ∣ n) (hl : 0 < l) (q : 2 ∣ l)

theorem clock_knot (i : ℤ) : (slab g h hk e hl q).time.axis.t i = i * k := by
  change (clockGrid k l (by omega) hl).knot i = _
  exact (clockGrid k l (by omega) hl).uniform (Nat.mul_comm k l) i

variable [NeZero n] [NeZero l] [NeZero N] [NeZero k]

omit [NeZero N] [NeZero k] in
theorem slab_anchor (x y τ : ℤ) :
    (slab g h hk e hl q).anchor (x,y,τ) =
      ((g.knot x:ZMod N),(g.knot y:ZMod N),((τ*k:ℤ):ZMod (k*l))) := by
  rw [Mesh.anchor,Partition.base_cast,Partition.base_cast,Partition.base_cast,clock_knot]
  rfl

theorem slab_law :
    let P := slab g h hk e hl q
    MeasurePreserving (P.separate (G := GroupQ)) (product probability (Edge N N (k*l)))
      ((product probability P.Internal).prod
        ((product probability P.Slot).prod (product probability P.Residual))) :=
  (slab g h hk e hl q).separate_haar probability

end KSVacuum.Haar.Forest.Rect
