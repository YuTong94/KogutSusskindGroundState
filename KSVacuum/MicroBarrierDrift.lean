import KSVacuum.MicroBarrierEstimate
import KSVacuum.MicroBarrierRelative

/-!
# Factoring the inward free drift from the normalized WKB density
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
variable {I : Type} [Fintype I] {A : LinkField I} {E : Profile I} {b : ℕ → Profile I}
  {a s C H : ℝ} {Y : LinkField I}

/-- The bounded part of the angular drift after removing the free drift. -/
def Remainder (A : LinkField I) (E : Profile I) (H s : ℝ) (Y : LinkField I) :=
  ∀ e i, |grad e i E s Y - diff e i (sigma A) Y/s| ≤ H*s

theorem drift_coordinate (ha : 0 < a) (hs : 0 < s) (v : a ≤ 1) (u : s ≤ 1) (hc : 0 ≤ C)
    (h : RegularAt E s Y) (k : ∀ j ≤ 3, RegularAt (b j) s Y)
    (d : Coefficients b C s Y) (r : Remainder A E H s Y) (e : I) (i : Fin 3) :
    |a*grad e i (wkbLog a E b) s Y + diff e i (sigma A) Y/s| ≤ H*s + a*(4*C) := by
  have z (x y b : ℝ) : a*((-1/a)*x + b) + y/s = -(x-y/s) + a*b := by
    field_simp
    ring
  rw [log_first ha hs h k,mix,z]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_mul,abs_of_pos ha]
  exact add_le_add (r e i) (mul_le_mul_of_nonneg_left (d.gradient hc hs.le u ha.le v e i) ha.le)

theorem drift_test {L : Profile I} {c : ℝ} (ha : a ≤ c) (hs : s ≤ c)
    (hc : 0 ≤ C) (hh : 0 ≤ H) (e : I) (G : LinkField I → ℝ)
    (u : ∀ i, |diff e i G Y| ≤ 1)
    (w : ∀ i, |a*grad e i L s Y + diff e i (sigma A) Y/s| ≤ H*s + a*(4*C)) :
    a * pairAt e (L s) G Y ≤ 3*(H+4*C)*c - pairAt e (sigma A) G Y/s := by
  rw [le_sub_iff_add_le,pairAt,pairAt,mul_sum,sum_div,← sum_add_distrib]
  apply (le_abs_self _).trans
  refine (sum_three (B := (H+4*C)*c) ?_).trans_eq (by ring)
  intro i
  have p := (abs_mul (a*grad e i L s Y + diff e i (sigma A) Y/s) (diff e i G Y)).le
  refine le_trans (le_of_eq ?_) (p.trans ((mul_le_of_le_one_right (abs_nonneg _) (u i)).trans
    ((w i).trans ?_)))
  · unfold grad
    congr 1
    ring
  rw [add_mul,mul_comm (4*C)]
  exact add_le_add (mul_le_mul_of_nonneg_left hs hh)
    (mul_le_mul_of_nonneg_right ha (by positivity))

end Barrier

end KSVacuum.Physical.PW.Micro
