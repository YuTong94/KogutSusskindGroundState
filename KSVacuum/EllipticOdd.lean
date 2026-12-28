import KSVacuum.EllipticAway

/-!
# The half-slab Green function as a sum over odd masses
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}

def green (c p : ℝ) := if p = 0 then c/2 else sinh (c*p)/(2*p*cosh (c*p))

def pole (c : ℝ) (n : ℕ) := mass (2*c) (2*n)
def length (B : ℝ) := 2*B/π

theorem pole_pos (hc : 0 < c) (n : ℕ) : 0 < pole c n := mass_pos (by positivity) _

theorem length_pos (hp : 0 < B) : 0 < length B := by unfold length; positivity

theorem pole_lower (hc : 0 < c) (l : c ≤ B) (n : ℕ) :
    (n:ℝ)+1 ≤ length B * pole c n := by
  unfold length pole mass
  push_cast
  field_simp
  linarith only [l,mul_le_mul_of_nonneg_right l (show 0 ≤ (n:ℝ) by positivity),
    mul_nonneg hc.le (show 0 ≤ (n:ℝ) by positivity)]

theorem odd_value (hc : 0 < c) (hp : 0 ≤ p) :
    (total (2*c) p - total (2*c/2) p/2)/2 = green c p := by
  rw [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  rcases hp.eq_or_lt with rfl|h
  · simp [green,total]
    ring
  simp only [total,green,ite_eq_right h.ne',mul_assoc (2:ℝ) c p,
    cosh_two_mul,sinh_two_mul]
  have s := sinh_pos_iff.mpr (mul_pos hc h)
  have v := cosh_pos (c*p)
  field_simp
  rw [sinh_sq]
  ring

theorem green_series (hc : 0 < c) (hp : 0 ≤ p) :
    HasSum (fun n => 1/c * (pole c n ^ 2 + p^2)⁻¹) (green c p) := by
  rw [← odd_value hc hp]
  apply ((odd_series (show 0 < 2*c by positivity) hp).div_const 2).congr_fun
  intro n
  unfold pole mass fractionTerm denominator
  rw [show ((((2*n:ℕ):ℝ)+1)*π/(2*c))^2 + p^2 =
    ((2*c*p)^2+((((2*n:ℕ):ℝ)+1)*π)^2)/(2*c)^2 by field_simp; ring]
  field_simp
  ring

theorem green_bounds (hc : 0 < c) (hp : 0 ≤ p) :
    0 ≤ green c p ∧ p * green c p ≤ 1/2 := by
  rcases hp.eq_or_lt with rfl|h
  · simp [green]
    positivity
  rw [green,ite_eq_right h.ne']
  have s := sinh_pos_iff.mpr (mul_pos hc h)
  have v := cosh_pos (c*p)
  refine ⟨by positivity,?_⟩
  field_simp
  rw [cosh_eq,sinh_eq]
  linarith [exp_pos (-(p*c))]

end KSVacuum.Uneven.Slab.Elliptic
