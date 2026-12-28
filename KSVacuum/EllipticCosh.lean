import KSVacuum.EllipticMaximum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic cosine weights at the cut locus of a circle
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
open Hessian

theorem cosh_small (p : 0 ≤ δ) (l : δ ≤ 1) : cosh δ ≤ 1 + δ^2 := by
  have a := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (show |δ| ≤ 1 by rwa [abs_of_nonneg p]))
  have b := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le
    (show |-δ| ≤ 1 by rwa [abs_neg,abs_of_nonneg p]))
  rw [Real.cosh_eq]
  linarith only [a,b]

theorem cosh_increase {x y : ℝ} (p : 0 ≤ x) (l : x ≤ y) : cosh x ≤ cosh y := by
  rwa [cosh_le_cosh,abs_of_nonneg p,abs_of_nonneg (p.trans l)]

theorem cosh_shift (x : ℝ) (p : 0 ≤ δ) : cosh (x+δ) ≤ exp δ * cosh x := by
  rw [cosh_eq,cosh_eq,neg_add,exp_add,exp_add]
  linarith only [mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_self p)) (exp_pos (-x)).le]

def bump (δ : ℝ) (z i : ZMod N) := cosh (δ * (Grid.cycle N).d i z)

omit [NeZero N] in
theorem bump_pos (δ : ℝ) (z i : ZMod N) : 0 < bump δ z i := cosh_pos _

omit [NeZero N] in
theorem bump_shift (p : 0 ≤ δ) (z i j : ZMod N) {s : ℝ}
    (h : (Grid.cycle N).d j i ≤ s) : bump δ z j ≤ exp (δ*s)*bump δ z i := by
  have d := (Grid.cycle N).nonneg j i
  have t := (Grid.cycle N).tri j i z
  unfold bump
  apply le_trans _ (cosh_shift (δ*(Grid.cycle N).d i z) (mul_nonneg p (d.trans h)))
  apply cosh_increase (mul_nonneg p ((Grid.cycle N).nonneg j z))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [h,t]) p

omit [NeZero N] in
theorem bump_diff (p : 0 ≤ δ) (l : δ ≤ 1) (z i j : ZMod N)
    (h : (Grid.cycle N).d j i ≤ 1) :
    |bump δ z j - bump δ z i| ≤ 2*δ*bump δ z i := by
  have t := bump_shift p z i j h
  have v := bump_shift p z j i (show (Grid.cycle N).d i j ≤ 1 by rw [Grid.flip]; exact h)
  rw [mul_one] at t v
  have r : exp δ - 1 ≤ 2*δ := by
    have q := (le_abs_self _).trans (abs_exp_sub_one_le (show |δ| ≤ 1 by rwa [abs_of_nonneg p]))
    rwa [abs_of_nonneg p] at q
  have q := bump_pos δ z i
  apply abs_le.mpr
  refine ⟨?_,by linarith only [t,mul_le_mul_of_nonneg_right r q.le]⟩
  rcases le_total (bump δ z i) (bump δ z j) with a|a
  · linarith only [a,mul_nonneg p q.le]
  linarith only [v,mul_le_mul_of_nonneg_right r (bump_pos δ z j).le,
    mul_le_mul_of_nonneg_left a p]

omit [NeZero N] in
theorem bump_lift (δ : ℝ) (i z : ZMod N) :
    bump δ z i = cosh (δ * ((i-z).valMinAbs:ℝ)) := by
  change cosh (δ * ((i-z).valMinAbs.natAbs:ℝ)) = _
  rw [Nat.cast_natAbs, Int.cast_abs]
  apply le_antisymm <;> rw [cosh_le_cosh,abs_mul,abs_mul,abs_abs]

theorem bump_dom (δ : ℝ) (i z : ZMod N) (v : ℤ) (e : i-z = (v:ZMod N)) :
    bump δ z i ≤ cosh (δ * (v:ℝ)) := by
  rw [bump_lift,e,cosh_le_cosh,abs_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Int.cast_abs,← Int.cast_abs]
  exact_mod_cast (show |(v:ZMod N).valMinAbs| ≤ |v| by
    rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs]
    exact_mod_cast reduction_dist (N := N) v)

theorem cosh_lap (p : 0 ≤ δ) (l : δ ≤ 1) (v : ℝ) :
    cosh (v+δ) + cosh (v-δ) - 2*cosh v ≤ 2*δ^2*cosh v := by
  rw [cosh_add,cosh_sub]
  linarith only [mul_le_mul_of_nonneg_left (cosh_small p l) (cosh_pos v).le]

theorem bump_lap (p : 0 ≤ δ) (l : δ ≤ 1) (i z : ZMod N) :
    bump δ z (i+1) + bump δ z (i-1) - 2*bump δ z i ≤ 2*δ^2*bump δ z i := by
  let v : ℤ := (i-z).valMinAbs
  have h : (v:ZMod N) = i-z := ZMod.coe_valMinAbs _
  have u := bump_dom (N := N) δ (i+1) z (v+1) (by rw [Int.cast_add,Int.cast_one,h]; abel)
  have w := bump_dom (N := N) δ (i-1) z (v-1) (by rw [Int.cast_sub,Int.cast_one,h]; abel)
  rw [Int.cast_add,Int.cast_one,mul_add,mul_one] at u
  rw [Int.cast_sub,Int.cast_one,mul_sub,mul_one] at w
  apply (sub_le_sub (add_le_add u w) (le_refl (2*bump δ z i))).trans
  rw [bump_lift]
  exact cosh_lap p l (δ*v)

end KSVacuum.Uneven.Slab.Elliptic
