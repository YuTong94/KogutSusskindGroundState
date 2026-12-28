import KSVacuum.MicroPath

/-!
# Successive integration of independent temporal links and intermediate planes
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace KSVacuum.TimeRing
set_option maxHeartbeats 105000

variable {Ω G : Type} [MeasurableSpace Ω] [MeasurableSpace G]
  (μ : Measure Ω) (ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {n k : ℕ}

variable {F : Ω → Ω → G → ℝ≥0∞}
  (h : Measurable (fun z : (Ω × Ω) × G => F z.1.1 z.1.2 z.2))


def bridgeMass (F : Ω → Ω → G → ℝ≥0∞) (k : ℕ) (x y : Ω) :=
  ∫⁻ z, micro F k x y z ∂microLaw μ ν k

include h in
theorem bridge_meas (k : ℕ) :
    Measurable (fun z : Ω × Ω => bridgeMass μ ν F k z.1 z.2) :=
  (micro_meas h k).lintegral_prod_right'

include h in
theorem link_meas (x y : Ω) : Measurable (F x y) :=
  h.comp (show Measurable (fun g : G => ((x,y),g)) by fun_prop)

include h in
theorem bridge_step (k : ℕ) (x y : Ω) :
    bridgeMass μ ν F (k+1) x y =
      ∫⁻ u, (∫⁻ g, F x u g ∂ν) * bridgeMass μ ν F k u y ∂μ := by
  let f := fun w : Paths (Ω × G) (k+1) => ∫⁻ g, micro F (k+1) x y (w,g) ∂ν
  have m : Measurable f := (micro_at h (k+1) x y).lintegral_prod_right'
  have e (a : Ω × G) :
      (∫⁻ z, f (Fin.cons a z) ∂base (μ.prod ν) k) =
        F x a.1 a.2 * bridgeMass μ ν F k a.1 y := by
    rw [bridgeMass,← lintegral_const_mul _ (micro_at h _ _ _),microLaw,
      lintegral_prod (fun z => F x a.1 a.2 * micro F k a.1 y z) ((measurable_const.mul (micro_at h k a.1 y)).aemeasurable)]
    simp only [f,micro,Fin.cons_zero,Fin.cons_succ]
  have b : Measurable (fun a : Ω × G => F x a.1 a.2 * bridgeMass μ ν F k a.1 y) :=
    (h.comp (show Measurable (fun a : Ω × G => ((x,a.1),a.2)) by fun_prop)).mul
      ((bridge_meas μ ν h k).comp (show Measurable (fun a : Ω × G => (a.1,y)) by fun_prop))
  rw [bridgeMass,microLaw,lintegral_prod _ (micro_at h (k+1) x y).aemeasurable]
  change (∫⁻ w, f w ∂base (μ.prod ν) (k+1)) = _
  rw [integrate_head _ m]
  refine Eq.trans (lintegral_congr e) ?_
  rw [lintegral_prod _ b.aemeasurable]
  exact lintegral_congr fun u => lintegral_mul_const (μ := ν) (bridgeMass μ ν F k u y)
    (link_meas h x u)

end KSVacuum.TimeRing
