import KSVacuum.RingExtension

/-!
# A finite path between retained times

A block of k+1 steps carries k internal spatial fields and k+1 temporal
links. The last temporal link closes the path at its prescribed endpoint.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace KSVacuum.TimeRing

variable {Ω G : Type} [MeasurableSpace Ω] [MeasurableSpace G]
  (μ : Measure Ω) (ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {n k : ℕ}


abbrev Micro (Ω G : Type) (k : ℕ) := Paths (Ω × G) k × G

def microLaw (k : ℕ) := (base (μ.prod ν) k).prod ν

instance (k : ℕ) : IsProbabilityMeasure (microLaw μ ν k) := by
  unfold microLaw
  infer_instance

def micro (F : Ω → Ω → G → ℝ≥0∞) : (k : ℕ) → Ω → Ω → Micro Ω G k → ℝ≥0∞
  | 0,x,y,z => F x y z.2
  | k+1,x,y,z => F x (z.1 0).1 (z.1 0).2 *
      micro F k (z.1 0).1 y (fun i => z.1 i.succ,z.2)

variable {F : Ω → Ω → G → ℝ≥0∞}
  (h : Measurable (fun z : (Ω × Ω) × G => F z.1.1 z.1.2 z.2))

include h

theorem micro_meas (k : ℕ) :
    Measurable (fun z : (Ω × Ω) × Micro Ω G k => micro F k z.1.1 z.1.2 z.2) := by
  induction k with
  | zero =>
    exact h.comp (show Measurable (fun z : (Ω × Ω) × Micro Ω G 0 => (z.1,z.2.2)) by fun_prop)
  | succ k ih =>
    have a : Measurable (fun z : (Ω × Ω) × Micro Ω G (k+1) =>
        ((z.1.1,(z.2.1 0).1),(z.2.1 0).2)) := by fun_prop
    have b : Measurable (fun z : (Ω × Ω) × Micro Ω G (k+1) =>
        (((z.2.1 0).1,z.1.2),((fun i : Fin k => z.2.1 i.succ),z.2.2))) := by fun_prop
    exact (h.comp a).mul (ih.comp b)

theorem micro_at (k : ℕ) (x y : Ω) : Measurable (micro F k x y) :=
  (micro_meas h k).comp (show Measurable (fun z : Micro Ω G k => ((x,y),z)) by fun_prop)

theorem micro_zero (x y : Ω) :
    (∫⁻ z, micro F 0 x y z ∂microLaw μ ν 0) = ∫⁻ g, F x y g ∂ν := by
  rw [microLaw,lintegral_prod _ (micro_at h 0 x y).aemeasurable]
  simp [micro]

omit h in
theorem integrate_head {f : Paths Ω (k+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂base μ (k+1)) =
      ∫⁻ x, ∫⁻ z, f (Fin.cons x z) ∂base μ k ∂μ := by
  let W := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0).symm
  unfold base
  rw [W.lintegral_map_equiv]
  refine (lintegral_prod _ (hf.comp W.measurable).aemeasurable).trans ?_
  simp only [Function.comp_apply]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
    Fin.insertNth_zero,Fin.zero_succAbove,cast_eq]

end KSVacuum.TimeRing
