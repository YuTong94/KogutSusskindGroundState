import KSVacuum.PairEval
import KSVacuum.YMProductDensity

/-!
# Exact extension of the closed heat chain by one independent field per step
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace KSVacuum.TimeRing

theorem forget_aux {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {f : X × Y → ℝ≥0∞} {g : X → ℝ≥0∞}
    (h : Measurable f) (a : ∀ᵐ x ∂μ, (∫⁻ y, f (x,y) ∂ν) = g x) :
    MeasurePreserving Prod.fst ((μ.prod ν).withDensity f) (μ.withDensity g) := by
  refine ⟨measurable_fst,?_⟩
  ext B hB
  rw [Measure.map_apply measurable_fst hB,withDensity_apply _ (measurable_fst hB),
    withDensity_apply _ hB,← lintegral_indicator (measurable_fst hB),
    ← lintegral_indicator hB,lintegral_prod _ (h.indicator (measurable_fst hB)).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [a] with x hx
  by_cases p : x ∈ B
  · rw [Set.indicator_of_mem p]
    exact Eq.trans (lintegral_congr fun y => Set.indicator_of_mem
      (show (x,y) ∈ Prod.fst ⁻¹' B from p) f) hx
  rw [Set.indicator_of_notMem p]
  exact Eq.trans (lintegral_congr fun y => Set.indicator_of_notMem
    (show (x,y) ∉ Prod.fst ⁻¹' B from p) f) lintegral_zero

variable {Ω G : Type} [MeasurableSpace Ω] [MeasurableSpace G]
  {μ : Measure Ω} {ν : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {n : ℕ}

def extended (F : Ω → Ω → G → ℝ≥0∞) (z : Paths Ω n × Paths G n) :=
  ∏ i : Fin n, F (z.1 i) (z.1 (finRotate n i)) (z.2 i)

variable {F : Ω → Ω → G → ℝ≥0∞}
  (hF : Measurable (fun z : (Ω × Ω) × G => F z.1.1 z.1.2 z.2))

include hF in
theorem extended_meas : Measurable (extended (n := n) F) := by
  unfold extended
  apply Finset.measurable_prod
  intro i _
  have k : Measurable (fun z : Paths Ω n × Paths G n =>
      ((z.1 i,z.1 (finRotate n i)),z.2 i)) := by fun_prop
  exact hF.comp k

include hF in
theorem integrate_aux (K : Transition μ) (hn : 2 ≤ n)
    (h : ∀ᵐ z ∂μ.prod μ, ENNReal.ofReal (K.k z.1 z.2) = ∫⁻ g, F z.1 z.2 g ∂ν) :
    MeasurePreserving Prod.fst
      (((base μ n).prod (base ν n)).withDensity (extended F)) (K.closed n) := by
  refine forget_aux (extended_meas hF) ?_
  have e (i : Fin n) : ∀ᵐ z ∂base μ n, ENNReal.ofReal (K.k (z i) (z (finRotate n i))) =
      ∫⁻ g, F (z i) (z (finRotate n i)) g ∂ν :=
    (eval_pair μ (rotate_ne hn i)).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr e] with z k
  have m (i : Fin n) : Measurable (F (z i) (z (finRotate n i))) :=
    hF.comp (show Measurable (fun g : G => ((z i,z (finRotate n i)),g)) by fun_prop)
  rw [Transition.ring,ENNReal.ofReal_prod_of_nonneg (fun i _ => (K.bound _ _).1)]
  refine (ProductLaw.lprod (E := fun _ : Fin n => G) (fun _ => ν)
    (fun i => F (z i) (z (finRotate n i))) m).trans ?_
  exact Finset.prod_congr rfl fun i _ => (k i).symm

end KSVacuum.TimeRing
