import KSVacuum.WeakGaussianClockResidue

/-!
# Unique local lift of active stencil indices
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

def center (d : ℕ) (p : Index) := p.1 / d / 2

def times (d : ℕ) (p : Index) := Icc (center d p - 4) (center d p + 4)

def slot (z : P.Residual × ℤ) := (labels h hl).symm (z.1,residue hq z.2)

theorem slot_injective (u : 8 < q) (p : Index) :
    Set.InjOn (slot h hl hq) ↑((univ : Finset P.Residual) ×ˢ times d p) := by
  rintro z a z' b e
  have x := mem_Icc.mp (mem_product.mp (mem_coe.mp a)).2
  have y := mem_Icc.mp (mem_product.mp (mem_coe.mp b)).2
  obtain ⟨r,s⟩ := Prod.mk.inj ((labels h hl).symm.injective e)
  exact Prod.ext r (residue_window hq u x y s)

omit [NeZero l] [NeZero n] [NeZero m] [NeZero N] [NeZero M] in
include straight in
theorem time_owner (p : Index) :
    (Q.parentCell (linkAt N M T p).1).2.2 = ((p.1/d:ℤ):ZMod l) := by
  have hd := Q.time.large
  have a : (0:ℤ) < d := by omega
  have b : Q.time.axis.cell p.1 = p.1/d := by
    apply Q.time.axis.cell_eq <;> rw [straight]
    · exact Int.ediv_mul_le _ a.ne'
    exact Int.lt_ediv_add_one_mul_self _ a
  change Q.time.owner p.1 = _
  rw [Q.time.owner_cast,b]

include straight in
theorem time_lift (p : Index) (r : Q.Residual)
    (a : Rect.Near 5 (Q.parentCell (linkAt N M T p).1) (Q.address r)) :
    ∃ t : ℤ, t ∈ times d p ∧ position hl (Q.address r).2.2 = residue hq t := by
  obtain ⟨u,b,e⟩ := a.time
  rw [time_owner straight,← Int.cast_add] at e
  refine ⟨(p.1/d+u)/2,mem_Icc.mpr ?_,by rw [e,position_residue]⟩
  unfold center
  omega

end Cells

end KSVacuum.Weak.Gaussian
