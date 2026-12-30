import KSVacuum.HaarFrame
import KSVacuum.RealGaussianVolume

/-!
# Translated Gaussian products on quotient coordinates
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommGroup Z] [MeasurableAdd₂ Z] [MeasurableNeg Z]
  [Measure.IsAddRightInvariant (volume : Measure Z)] [SFinite (volume : Measure Z)]

def center (s : Y → Z) (h : Measurable s) : Y × Z ≃ᵐ Y × Z where
  toFun z := (z.1,z.2-s z.1)
  invFun z := (z.1,z.2+s z.1)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.sub (h.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.add (h.comp measurable_fst))

theorem center_law (s : Y → Z) (h : Measurable s) :
    MeasurePreserving (center s h) (volume.prod volume) (volume.prod volume) := by
  have a : MeasurePreserving (fun z : Y × Z => (z.1,z.2 + -s z.1))
      (volume.prod volume) (volume.prod volume) :=
    Haar.fiber (F := fun y z => z + -s y)
      (measurable_snd.add (h.comp measurable_fst).neg)
      (fun y => measurePreserving_add_right volume (-s y))
  simp only [← sub_eq_add_neg] at a
  exact a

theorem split_integral [SFinite (volume : Measure Y)] {J : ℝ} (j : 0 ≤ J)
    (e : X ≃ᵐ Y × Z)
    (p : MeasurePreserving e volume (ENNReal.ofReal J • (volume.prod volume)))
    (s : Y → Z) (h : Measurable s) (f : X → ℝ) (g : Y → ℝ) (r : Z → ℝ)
    (a : ∀ x, f x = g (e x).1 * r ((e x).2 - s (e x).1)) :
    (∫ x, f x) = J * ((∫ y, g y) * ∫ z, r z) := by
  let t : Y × Z → ℝ := fun y => g y.1 * r y.2
  have b : (∫ x, f x) = ∫ x, t (center s h (e x)) :=
    integral_congr_ae (Filter.Eventually.of_forall a)
  rw [b,p.integral_comp' (fun y => t (center s h y)),integral_smul_measure,
    ENNReal.toReal_ofReal j,smul_eq_mul,(center_law s h).integral_comp' t]
  exact congrArg (J * ·) (integral_prod_mul g r)

end KSVacuum.Weak.Gaussian
