import KSVacuum.WeakSymbolPeriods
import KSVacuum.WeakMaxwellPolynomial

/-!
# Exact regrouping of twisted response forms into paired time cells
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


open CircleLog TreeChart TreeChart.Twisted
open Uneven.Slab Uneven.Slab.Elliptic Exhaustion Energy.Flow
variable {d N M T W q X Y : ℕ} [NeZero N] [NeZero M] [NeZero T] [NeZero W]
  {r f : Uneven.AxisMap d} {c B β : ℝ}

theorem charge_chunks (hq : 0 < q) (e : T = q*W) (p : r.Repeats N X) (v : f.Repeats M Y)
    (grid : CompleteGrid r f c B β) (hc : 0 < c) (D : Responses r f c)
    (A : Index → ℍ) :
    (∑ x : Vert N M T, Twisted.charge D (root x) A) =
      ∑ j : Fin q, ∑ x : Vert N M W, ∑ a,
        D.value (root x) (Twisted.component A a ∘ Energy.offset ((j.val:ℤ)*W,0,0)) := by
  subst T
  let : NeZero q := ⟨hq.ne'⟩
  rw [← (Probe.chunks q W).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  rw [Twisted.charge,Probe.chunks_root]
  refine sum_congr rfl fun a _ => ?_
  rw [D.shift_value p v W _ grid hc]
  simp [Energy.stride]

end Cells

end KSVacuum.Weak.Gaussian
