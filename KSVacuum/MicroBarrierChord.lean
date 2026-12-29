import KSVacuum.MicroBarrierRadius

/-!
# Angular Laplacian and gradient of the radial test
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
variable {I : Type} (A : LinkField I) (e : I) (Y : LinkField I)

theorem height_diff (i : Fin 3) :
    diff e i (height A e) Y = -realSpeed (A e) i (Y e) := by
  have h := ((realPart_first (A e) i).along (Y e) 0).const_sub 1
  simp only [diff,height,turnAt_self]
  simpa only [turn_zero] using h.deriv

theorem height_second (i : Fin 3) :
    diff e i (diff e i (height A e)) Y = realPart (A e) (Y e) / 4 := by
  have h := ((realPart_second (A e) i).along (Y e) 0).neg
  change deriv (fun t => diff e i (height A e) (turnAt e i t Y)) 0 = _
  simp only [height_diff,turnAt_self]
  simpa only [turn_zero,neg_div,neg_neg] using! h.deriv

theorem height_lap : lapAt e (height A e) Y = 3 * (1-height A e Y) / 4 := by
  rw [lapAt_diff]
  simp only [height_second,height,sub_sub_cancel,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem height_pair :
    pairAt e (height A e) (height A e) Y = (1-(realPart (A e) (Y e))^2)/4 := by
  simp only [pairAt,height_diff,← sq,neg_sq,realPart_speed]

theorem height_pair_le :
    pairAt e (height A e) (height A e) Y ≤ height A e Y / 2 := by
  rw [height_pair,height]
  nlinarith [sq_nonneg (1-realPart (A e) (Y e))]

theorem height_diff_le (i : Fin 3) : |diff e i (height A e) Y| ≤ 1 := by
  have v := single_le_sum (s := (univ : Finset (Fin 3)))
    (f := fun j => (realSpeed (A e) j (Y e))^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [realPart_speed] at v
  rw [height_diff,abs_neg]
  nlinarith [sq_abs (realSpeed (A e) i (Y e)),sq_nonneg (realPart (A e) (Y e))]

theorem height_lt {R : ℝ} (u : R ≤ π) (h : geodesic (A e) (Y e) < R) :
    height A e Y < radial R := by
  rw [height_eq]
  exact radial_strict (geodesic_bounds _ _).1 (by linarith [pi_pos]) h

theorem height_ge {R : ℝ} (hr : 0 ≤ R) (h : R ≤ geodesic (A e) (Y e)) :
    radial R ≤ height A e Y := by
  rw [height_eq]
  exact radial_mono hr (geodesic_bounds _ _).2 h

end Barrier

end KSVacuum.Physical.PW.Micro
