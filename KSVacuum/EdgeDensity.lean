import KSVacuum.PairRectangles

/-!
# Integrating conditional weights against the unshifted one-plane law
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Physical
open Haar Transfer Bands TimeRing

variable {N m n k : ℕ} {x x₀ X δ t A : ℝ} {hm : 1 < m} {w : Costs}

namespace Problem
variable (p : Problem N m) (ht : 0 < t)

theorem edge_formula : p.edgeLaw ht = (law N).withDensity
    (fun U => ENNReal.ofReal (‖p.kernel ht U‖ ^ 2)) := by
  ext A hA
  have h : Integrable (fun U => ‖p.kernel ht U‖ ^ 2) (law N) :=
    (Lp.memLp _).norm.integrable_sq
  rw [← ENNReal.ofReal_toReal (measure_ne_top (p.edgeLaw ht) A),
    ← Measure.real,p.edge_apply ht hA,withDensity_apply _ hA,
    ofReal_integral_eq_lintegral_ofReal h.integrableOn.integrable
      (ae_of_all _ fun _ => sq_nonneg _)]

theorem edge_test (A : Set (Config N)) (g : Config N → ℝ) :
    ∫ U in A, g U ∂p.edgeLaw ht =
      ∫ U in A, ‖p.kernel ht U‖ ^ 2 * g U ∂law N := by
  have h : Measurable (fun U => ENNReal.ofReal (‖p.kernel ht U‖ ^ 2)) :=
    ((Lp.stronglyMeasurable (p.kernel ht)).norm.measurable.pow_const _).ennreal_ofReal
  rw [p.edge_formula ht,setIntegral_withDensity_eq_setIntegral_toReal_smul' A h
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

end Problem
end KSVacuum.Physical
