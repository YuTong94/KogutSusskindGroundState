import KSVacuum.RectWordContinuous
import KSVacuum.QuaternionHaar
import KSVacuum.ConnectorError
import KSVacuum.Blocking

/-!
# Borel normalization with the straight fallback and its two-sided symmetries
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

open scoped Quaternion
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (U : Edge N M T → GroupQ)
  (v : Vert n m l) (s : P.Star) (p : Port)

def normalize (q : ℍ) (w : GroupQ) : GroupQ :=
  unit (Profile.exactRule.normalize q (reprQ w)) (Profile.exactRule_unit _ _ (repr_unit _))

theorem normalize_repr (q : ℍ) (w : GroupQ) :
    reprQ (normalize q w) = if ‖q‖ = 0 then reprQ w else ‖q‖⁻¹ • q := rfl

theorem normalize_same (w : GroupQ) : normalize (reprQ w) w = w := by
  apply Subtype.ext
  exact Profile.normalize_unit _ (repr_unit _) _

theorem repr_injective : Function.Injective reprQ := fun _ _ h => Subtype.ext h

theorem inv_repr (w : GroupQ) : reprQ w⁻¹ = star (reprQ w) := rfl

theorem normalize_inverse (q : ℍ) (w : GroupQ) :
    normalize (star q) w⁻¹ = (normalize q w)⁻¹ := by
  apply repr_injective
  rw [inv_repr,normalize_repr,normalize_repr,Quaternion.norm_star,inv_repr]
  split <;> simp

theorem normalize_two (q : ℍ) (w g h : GroupQ) :
    normalize (reprQ g * q * reprQ h) (g * w * h) = g * normalize q w * h := by
  apply repr_injective
  rw [map_mul,map_mul,normalize_repr,normalize_repr,map_mul,map_mul,norm_mul,norm_mul,
    repr_unit,repr_unit,one_mul,mul_one]
  split <;> simp

theorem measurable_normalize : Measurable (fun z : ℍ × GroupQ => normalize z.1 z.2) := by
  apply Measurable.subtype_mk
  change Measurable (fun z : ℍ × GroupQ => reprQ (normalize z.1 z.2))
  simp only [normalize_repr]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst.norm measurable_const)
    (measurable_repr.comp measurable_snd) (measurable_fst.norm.inv.smul measurable_fst)

end KSVacuum.Haar.Forest.Rect
