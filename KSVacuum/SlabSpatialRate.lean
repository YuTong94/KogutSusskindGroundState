import KSVacuum.SlabProfile

/-!
# Uniform exponential weighting on all the unequal tori
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t ε δ : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)

def ceiling (B : ℝ) := 1 + √B + 2*√B + 6*(B/π)
def spatialRate (B : ℝ) := allowance B / (24*ceiling B)

theorem ceiling_ge (hb : 0 ≤ B) : 1 ≤ ceiling B := by
  unfold ceiling
  linarith [sqrt_nonneg B,show 0 ≤ B/π by positivity]

theorem spatialRate_pos (hb : 0 < B) : 0 < spatialRate B := by
  have b := zero_lt_one.trans_le (ceiling_ge hb.le)
  exact div_pos (allowance_pos _) (by positivity)

theorem spatialRate_le (hb : 0 < B) : 4*spatialRate B ≤ 1 := by
  have b := ceiling_ge hb.le
  rw [spatialRate,← mul_div_assoc,div_le_iff₀ (by linarith)]
  linarith [allowance_le B]

include a in
theorem Parameters.cap : ratio c ≤ ceiling B := by
  have p := (scale_c a.length).trans a.aspect
  have q := (inv_le_scale a.length).trans a.aspect
  unfold ratio ceiling
  gcongr

include a in
theorem spatial_tolerance : Tolerance c (24*spatialRate B) (allowance B) := by
  have hβ := spatialRate_pos a.positive
  have l := zero_lt_one.trans_le (ceiling_ge a.positive.le)
  apply tolerance a.length (by positivity) _ (allowance_le _)
  apply (mul_le_mul_of_nonneg_right a.cap (by positivity : 0 ≤ 24*spatialRate B)).trans_eq
  unfold spatialRate
  field_simp

/-- The inverse estimate includes weights on the fine field, both coarse
multipliers and the original energy and gauge derivatives of the weighted field. -/
theorem spatial_inverse (z : ZMod N × ZMod N) (y : System N m) :
    let w := weights g f (spatialRate B) z m
    size k D c t (w.up (solve h p' a y)) ≤ 6 * inverseBound B * forceSize (w.up y) :=
  weighted_inverse h p' a (slow_weights h p' z (spatialRate_pos a.positive).le
    (spatialRate_le a.positive)) (spatial_tolerance a) y

end KSVacuum.Uneven.Slab
