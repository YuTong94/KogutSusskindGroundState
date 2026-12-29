import KSVacuum.MicroBarrierResidual
import KSVacuum.MicroBarrierCoefficients

/-!
# The volume-linear fourth-order error for the normalized WKB density
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

private theorem combine {x y b c : ℝ} (u : |x| ≤ b) (v : |y| ≤ c) :
    |x+y| ≤ b+c := (abs_add_le _ _).trans (add_le_add u v)

theorem omitted_bound {a d B C : ℝ} {Q : ℕ → ℕ → ℝ} (ha : 0 ≤ a) (v : a ≤ 1)
    (h : |d| ≤ B) (w : ∀ i j, i ≤ 3 → j ≤ 3 → 3 ≤ i+j → |Q i j| ≤ C) :
    |omitted a d Q| ≤ B + 10*C := by
  have t {x b : ℝ} (g : |x| ≤ b) : |a*x| ≤ b := by
    rw [abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) v).trans g
  have p (i j : ℕ) (d : i ≤ 3 ∧ j ≤ 3 ∧ 3 ≤ i+j) := w i j d.1 d.2.1 d.2.2
  have r₆ := t (p 3 3 (by decide))
  have r₅ := t (combine (combine (p 2 3 (by decide)) (p 3 2 (by decide))) r₆)
  have r₄ := t (combine (combine (combine (p 1 3 (by decide)) (p 2 2 (by decide)))
    (p 3 1 (by decide))) r₅)
  exact (combine (combine h (combine (combine (combine (p 0 3 (by decide)) (p 1 2 (by decide)))
    (p 2 1 (by decide))) (p 3 0 (by decide)))) r₄).trans_eq (by ring)

def residualPrice (C : ℝ) := (3*C + 30*C^2)/2

theorem residualPrice_nonneg {C : ℝ} (h : 0 ≤ C) : 0 ≤ residualPrice C := by
  unfold residualPrice
  positivity

variable {I : Type} [Fintype I] {E : Profile I} {b : ℕ → Profile I} {a s C : ℝ}
  {Y : LinkField I} {V : LinkField I → ℝ}

theorem residual_bound (ha : 0 < a) (hs : 0 < s) (v : a ≤ 1) (u : s ≤ 1) (hc : 0 ≤ C)
    (h : RegularAt E s Y) (k : ∀ j ≤ 3, RegularAt (b j) s Y)
    (hj : speed E s Y + 1/2 * pairing (E s) (E s) Y = V Y)
    (tr : TransportAt E b s Y) (d : Coefficients b C s Y) :
    |residual a V (wkbLog a E b) s Y| ≤
      residualPrice C * (Fintype.card I:ℝ) * a^4 * s^3 := by
  rw [residual_eq ha hs h k hj tr,abs_mul,abs_div,abs_neg,abs_of_pos (by positivity :
    0 < a^4),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have m := omitted_bound (Q := fun i j => pairing (b i s) (b j s) Y)
    ha.le v d.lap (d.pair hc hs.le u)
  refine (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ a^4/2)).trans_eq ?_
  unfold residualPrice
  ring

end Barrier

end KSVacuum.Physical.PW.Micro
