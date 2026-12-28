import KSVacuum.SlabSystemShift

/-!
# Uniform inverse with two-sided spatial weights
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t ε δ : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {w : Weighting N m} (r : w.Slow g f ε) (e : Tolerance c ε δ)

def allowance (B : ℝ) := 1/(1+252*inverseBound B)

theorem allowance_pos (B : ℝ) : 0 < allowance B := by
  have := inverseBound_nonneg B
  unfold allowance
  positivity

theorem allowance_le (B : ℝ) : allowance B ≤ 1 := by
  have := inverseBound_nonneg B
  exact div_le_self (by norm_num) (by linarith)

theorem allowance_small (B : ℝ) : 252*inverseBound B * allowance B ≤ 1 := by
  have := inverseBound_nonneg B
  rw [allowance,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

include h p' a r in
theorem weighted_estimate (d : Tolerance c ε (allowance B)) {X : ℝ} (hx : 0 ≤ X)
    (y : System N m) (s : tested k D c t X (w.up (saddle g f D c t N m y))) :
    size k D c t (w.up y) ≤ 6 * inverseBound B * X := by
  let z := w.up y
  let q := size k D c t z
  have hq : 0 ≤ q := size_nonneg _
  have ht : tested k D c t (X + 42*allowance B*q) (saddle g f D c t N m z) := by
    intro x
    have b := saddle_change h p' a r d x z
    rw [show w.down z = y from w.cancel y,w.move,norm_sub_rev] at b
    apply (norm_le_norm_sub_add _ _).trans ((add_le_add b (s x)).trans_eq ?_)
    unfold q
    ring
  have f := tested_estimate h p' a
    (add_nonneg hx (mul_nonneg (mul_nonneg (by norm_num) (allowance_pos _).le) hq)) z ht
  change q ≤ _
  change q ≤ 3 * inverseBound B * (X + 42*allowance B*q) at f
  linarith only [f,mul_le_mul_of_nonneg_right (allowance_small B) hq]

def forceSize (x : System N m) := ‖x.1‖ + ‖x.2.1‖ + ‖x.2.2‖

theorem force_test (y : System N m) : tested k D c t (forceSize y) y := by
  intro x
  obtain ⟨a,b,g,_⟩ := bound_parts (k := k) (D := D) (t := t) (c := c) x
  rw [bracket,forceSize,mul_comm,mul_add,mul_add]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _)))
      ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _)))))
    ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right g (norm_nonneg _))))

include r in
theorem weighted_inverse (d : Tolerance c ε (allowance B)) (y : System N m) :
    size k D c t (w.up (solve h p' a y)) ≤ 6 * inverseBound B * forceSize (w.up y) :=
  weighted_estimate h p' a r d (by unfold forceSize; positivity) _ (by
    rw [solve_eq]
    exact force_test _)

end KSVacuum.Uneven.Slab
