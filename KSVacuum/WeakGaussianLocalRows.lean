import KSVacuum.WeakGaussianBypass
import KSVacuum.WeakGaussianWinding

/-!
# Physical residual and tree values on a chosen time sheet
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

omit [NeZero n] [NeZero m] [NeZero l] [NeZero W] in
theorem slot_link (e : Edge N M T) : linkAt N M T (TreeChart.Twisted.slotAt (root e.1) e.2) = e := by
  change (TreeChart.project N M T (root e.1),e.2) = e
  rw [root_projects]

theorem restrict_tree (r : Q.Internal) :
    restrictField N M T (chartLift h hl hq w y) (Q.link r.val) = 0 := by
  rw [restrictField,chartLift,slot_link,velocity_tree]

omit [NeZero W] in
include straight in
theorem slot_time (f : T = l*d) (i : Q.Residual) :
    ((position hl (Q.address i).2.2).val:ℤ) = center d
      (TreeChart.Twisted.slotAt (root i.val.val.1) i.val.val.2) := by
  let z := TreeChart.Twisted.slotAt (root i.val.val.1) i.val.val.2
  have a : (Q.address i).2.2 = ((z.1/d:ℤ):ZMod l) := by
    have x := time_owner straight (TreeChart.Twisted.slotAt (root i.val.val.1) i.val.val.2)
    rw [slot_link] at x
    exact x
  have hd : (0:ℤ) < d := by have := Q.time.large; omega
  have z₀ : 0 ≤ z.1 := Nat.cast_nonneg _
  have lt : z.1 < (T:ℤ) := Int.ofNat_lt.mpr (ZMod.val_lt i.val.val.1.2.2)
  rw [f,Nat.cast_mul] at lt
  have b : ((Q.address i).2.2.val:ℤ) = z.1/d := by
    rw [a,ZMod.val_intCast,Int.emod_eq_of_lt
      (Int.ediv_nonneg z₀ hd.le) ((Int.ediv_lt_iff_lt_mul hd).mpr lt)]
  change ((((Q.address i).2.2.val/2:ℕ):ℤ)) = z.1/d/2
  omega

include straight u in
theorem restrict_free (f : T = l*d) (Ω : GroupQ) (z : Space P.Residual q × Fin 3 → ℝ)
    (i : Q.Residual) :
    restrictField N M T (chartLift h hl hq w (continuation hq (rotation Ω) z))
      i.val.val = embed (fun a => z (labels h hl i,a)) := by
  let p := TreeChart.Twisted.slotAt (root i.val.val.1) i.val.val.2
  let t := position hl (Q.address i).2.2
  have a : (t.val:ℤ) ∈ times d p := by
    apply mem_Icc.mpr
    have : (t.val:ℤ) = center d p := slot_time hl straight f i
    omega
  have b : closeTime d p hq t = t.val := by
    simpa only [residue_nat] using close_time hq u a
  rw [restrictField,chartLift,slot_link,velocity_free,localInput]
  change embed (continuation hq (rotation Ω) z (h.residual i) (0+closeTime d p hq t)) = _
  rw [b,zero_add,continued_at]
  rfl

end Cells

end KSVacuum.Weak.Gaussian
