import KSVacuum.RingDistortion

/-!
# Transferring the endpoint comparison across all pin strengths
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

namespace Problem
variable {s : ℝ} {v : Hilbert N}

open Set Real
variable {x₀ : ℝ} (ht : 0 < t) (w : Retention (Config N))

def kept : p.Retained ht where
  row := w.part (p.shiftedHeat ht).row
  square := w.part_mem (Lp.memLp _)
  pos := (w.part_valid (p.heat_rows_positive _ _)).1
  sub := (w.part_valid (p.heat_rows_positive _ _)).2

theorem kept_acts : w.Acts (p.kept ht w).rows := rfl

theorem kept_value :
    ∀ᵐ U ∂law N, ∀ᵐ V ∂law N, (p.kept ht w).rows.full U V =
      exp (t/p.x*p.level 0)*p.kernel (div_pos ht p.hx) U V :=
  p.shift_row _ _

def lowerFactor (t : ℝ) := exp (t/p.x*(p.level 0 - p.bare.level 0 - p.shift))
def upperFactor (t : ℝ) := exp (t/p.x*(p.bare.level 0 - p.level 0))

theorem kept_lower : (p.bare.kept ht w).rows.Below (p.kept ht w).rows (p.lowerFactor t) := by
  filter_upwards [p.kept_value ht w,p.bare.kept_value ht w,p.kernel_bounds (div_pos ht p.hx)]
    with U a b k
  filter_upwards [a,b,k] with V e f q
  rw [e,f,lowerFactor]
  apply le_trans _ (mul_le_mul_of_nonneg_left q.1 (exp_pos _).le)
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  apply le_of_eq
  change exp (_+t/p.x*p.bare.level 0) * _ = _
  congr 2
  ring

theorem kept_upper : (p.kept ht w).rows.Below (p.bare.kept ht w).rows (p.upperFactor t) := by
  filter_upwards [p.kept_value ht w,p.bare.kept_value ht w,p.kernel_bounds (div_pos ht p.hx)]
    with U a b k
  filter_upwards [a,b,k] with V e f q
  rw [e,f,upperFactor,← mul_assoc,← exp_add]
  rw [show t/p.x*(p.bare.level 0 - p.level 0)+t/p.x*p.level 0 =
    t/p.x*p.bare.level 0 by ring]
  exact mul_le_mul_of_nonneg_left q.2 (exp_pos _).le

include ht in
theorem transfer_cost (ht' : t ≤ 2) (hx : 0 < x₀) (h : x₀ ≤ p.x) (hu : p.u ≤ 1) :
    2*(t/p.x)*p.shift ≤ 64/x₀^2 := by
  have a := p.hx
  have b := p.hu
  calc
    _ = 32*t*p.u/p.x^2 := by unfold shift; field_simp; ring
    _ ≤ 64/x₀^2 := div_le_div₀ (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hu ht.le]) (by positivity) (by gcongr)

def distortion (ht' : t ≤ 2) (hx : 0 < x₀) (h : x₀ ≤ p.x) (hu : p.u ≤ 1) :
    Rows.Distortion (p.bare.kept ht w).rows (p.kept ht w).rows
      (p.bare.spectrum.Q (2*t/p.x)) (p.spectrum.Q (2*t/p.x)) (64/x₀^2) where
  a := p.lowerFactor t
  b := p.upperFactor t
  pos := exp_pos _
  pos' := exp_pos _
  down := p.kept_lower ht w
  up := p.kept_upper ht w
  cost := by
    rw [lowerFactor,upperFactor,sq (exp _),sq (exp _),← exp_add,← exp_add,← exp_add,exp_le_exp]
    linarith only [p.transfer_cost ht ht' hx h hu]
  mass := (p.bare.kept ht w).total
  mass' := (p.kept ht w).total
  total := zero_lt_one.trans_le (p.bare.spectrum.Q_ge_one (by have := p.hx; positivity))
  total' := zero_lt_one.trans_le (p.spectrum.Q_ge_one (by have := p.hx; positivity))

end Problem
end KSVacuum.Physical
