import KSVacuum.WeakGaussianRay
import KSVacuum.WeakGaussianChartLift
import KSVacuum.WeakMaxwellFlatRead

/-!
# Zero winding readout for fields lifted from the free stencil
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


open CircleLog
variable {d n m l q N M T W : ℕ}
  [NeZero N] [NeZero M] [NeZero W] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  {P : Mesh d N M W n m 2} {Q : Mesh d N M T n m l}
  (h : MeshTiling P Q) (hl : l = q*2)

open Uneven.Slab.Elliptic.Exhaustion
variable (hq : 0 < q) (straight : ∀ i, Q.time.axis.t i = i*d)

open TreeChart Hessian.Cover
variable (w : Window d)

open TreeChart.Twisted
variable (u : 8 < q) (y : P.Residual → ℤ → Color)

omit [NeZero l] [NeZero n] [NeZero m] [NeZero N] [NeZero M] [NeZero T] in
include straight in
theorem same_read {A B : Index → ℍ} (p : Index)
    (a : ∀ z : Index, p.1*d ≤ z.1 ∧ z.1 ≤ (p.1+1)*d → A z = B z) :
    readCover Q A p = readCover Q B p := by
  rw [readCover,readCover]
  apply congrArg (fun f : KSVacuum.Sample d → ℍ => avg f)
  funext i
  apply same_bypass a
  · simp only [blockOrigin,Energy.Flow.origin,straight,add_mul,one_mul]
    omega
  rcases p with ⟨t,i',x⟩
  fin_cases i' <;> simp [blockOrigin,Energy.Flow.origin,blockSpan,hop,straight,
    add_mul]

include straight u in
theorem chart_readout : readCover Q (chartLift h hl hq w y) = 0 := by
  funext p
  let i : Index := (p.1*d,p.2)
  let Y := localInput h hl hq y 0 i
  have hd : (0:ℤ) < d := by have := Q.time.large; omega
  have q : i.1/d = p.1 := Int.mul_ediv_cancel _ hd.ne'
  have a : ∀ z : Index, p.1*d ≤ z.1 ∧ z.1 ≤ (p.1+1)*d →
      chartLift h hl hq w y z = periodize (Linearized.velocity Q w Y) z := by
    intro z b
    apply chart_near h hl hq straight w u y z i
    rw [q]
    have s := (Int.le_ediv_iff_mul_le hd).mpr b.1
    have v : z.1/d < p.1+1+1 := by
      rw [Int.ediv_lt_iff_lt_mul hd,add_mul,one_mul]
      omega
    omega
  rw [same_read straight _ a,flat_read,velocity_read]
  rfl

end Cells

end KSVacuum.Weak.Gaussian
