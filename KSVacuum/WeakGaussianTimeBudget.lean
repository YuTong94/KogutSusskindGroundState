import KSVacuum.WeakGaussianUnwind
import KSVacuum.WeakGaussianStencil
import KSVacuum.RectTreeAction

/-!
# Temporal reach of the lifted local chart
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

open Energy.Flow

omit [NeZero N] [NeZero M] [NeZero T] [NeZero W] [NeZero n] [NeZero m] [NeZero l] in
theorem paired_bound (a r : ℤ) (hd : (0:ℤ) < d) (p : 0 ≤ r) (s : r < 2*d)
    (t : ℤ) (b : (a+r)/d/2 - 4 ≤ t ∧ t ≤ (a+r)/d/2 + 4) :
    |t| ≤ 5 + (a.natAbs:ℤ) := by
  have h : (a.natAbs:ℤ) ≤ (a.natAbs:ℤ)*d :=
    le_mul_of_one_le_right (by omega) (by omega)
  have x : -((a.natAbs:ℤ)) ≤ (a+r)/d := by
    rw [Int.le_ediv_iff_mul_le hd,neg_mul]
    omega
  have y : (a+r)/d < (a.natAbs:ℤ)+2 := by
    rw [Int.ediv_lt_iff_lt_mul hd,add_mul]
    omega
  exact abs_le.mpr (by omega)

theorem unwound_time (e : W = 2*d) (v : Vert N M W) (p : Index) (z : P.Residual × ℤ)
    (a : unwound h hl hq w (link root p v) z ≠ 0) :
    |(z.2:ℝ)| ≤ 5 + rootDist 0 p := by
  have b := mem_Icc.mp (unwound_active h hl hq w a).1
  have k := Q.time.large
  have t := ZMod.val_lt v.2.2
  have c := paired_bound (d:=d) p.1 (v.2.2.val:ℤ) (by omega) (by omega) (by omega) z.2 b
  have x : |(z.2:ℝ)| ≤ 5 + (p.1.natAbs:ℝ) := by
    have u := Int.cast_le (R:=ℝ) |>.mpr c
    simpa only [Int.cast_abs,Int.cast_add,Int.cast_natCast,Int.cast_ofNat] using u
  apply x.trans
  simp only [rootDist,Prod.fst_zero,zero_sub,Int.natAbs_neg]
  exact add_le_add_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) _

end Cells

end KSVacuum.Weak.Gaussian
