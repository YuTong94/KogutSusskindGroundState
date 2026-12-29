import KSVacuum.MicroHeatSpectral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Changing only one marginal of a finite product integral
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Survival

variable {I Ω : Type} [DecidableEq I] [MeasurableSpace Ω] (i : I)

abbrev Others (i : I) (Ω : Type) := {j : I // j ≠ i} → Ω

def divide (i : I) (Ω : Type) [MeasurableSpace Ω] : (I → Ω) ≃ᵐ Ω × Others i Ω :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => Ω) (· = i)).trans
    ((MeasurableEquiv.piUnique (fun _ => Ω)).prodCongr (MeasurableEquiv.refl _))

def join (y : Others i Ω) (x : Ω) : I → Ω := (divide i Ω).symm (x,y)

@[simp] theorem join_same (y : Others i Ω) (x : Ω) : join i y x i = x :=
  congrArg Prod.fst ((divide i Ω).apply_symm_apply (x,y))

theorem join_other (y : Others i Ω) (x : Ω) (j : I) (h : j ≠ i) :
    join i y x j = y ⟨j,h⟩ :=
  congrFun (congrArg Prod.snd ((divide i Ω).apply_symm_apply (x,y))) ⟨j,h⟩

theorem join_continuous [TopologicalSpace Ω] (y : Others i Ω) : Continuous (join i y) := by
  apply continuous_pi
  intro j
  by_cases e : j = i
  · subst j
    simp only [join_same]
    exact continuous_id
  simp only [join_other i y _ j e]
  exact continuous_const

variable [Fintype I] (μ : I → Measure Ω) [∀ j, IsFiniteMeasure (μ j)]

abbrev rest := Measure.pi (fun j : {j : I // j ≠ i} => μ j.val)

theorem divide_preserving : MeasurePreserving (divide i Ω) (Measure.pi μ)
    ((μ i).prod (rest i μ)) := by
  have a := measurePreserving_piEquivPiSubtypeProd μ (· = i)
  let : Fintype {j : I // j = i} := Subtype.fintype (fun j => j = i)
  have h : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : {j : I // j = i} => Ω))
      (Measure.pi (fun j => μ j.val)) (μ i) :=
    measurePreserving_piUnique (X := fun _ => Ω) (fun j : {j : I // j = i} => μ j.val)
  exact (h.prod (MeasurePreserving.id (rest i μ))).comp a

theorem fiber_integral {F : (I → Ω) → ℝ} (h : Integrable F (Measure.pi μ)) :
    (∫ x, F x ∂Measure.pi μ) =
      (∫ y, ∫ t, F (join i y t) ∂μ i ∂rest i μ) ∧
    Integrable (fun y => ∫ t, F (join i y t) ∂μ i) (rest i μ) := by
  have p := (divide_preserving i μ).symm _
  have e := (p.integrable_comp_emb (divide i Ω).symm.measurableEmbedding).mpr h
  exact ⟨(p.integral_comp' F).symm.trans (integral_prod_symm _ e),e.integral_prod_right⟩

theorem fiber_compare (ν : I → Measure Ω) [∀ j, IsFiniteMeasure (ν j)]
    (agree : ∀ j, j ≠ i → μ j = ν j) {F : (I → Ω) → ℝ}
    (h : Integrable F (Measure.pi μ)) (k : Integrable F (Measure.pi ν))
    {c : ℝ} (b : ∀ y, c * (∫ t, F (join i y t) ∂μ i) ≤ ∫ t, F (join i y t) ∂ν i) :
    c * (∫ x, F x ∂Measure.pi μ) ≤ ∫ x, F x ∂Measure.pi ν := by
  obtain ⟨a,d⟩ := fiber_integral i μ h
  obtain ⟨w,f⟩ := fiber_integral i ν k
  have r : rest i μ = rest i ν := congrArg Measure.pi
    (funext fun j : {j : I // j ≠ i} => agree j.val j.property)
  rw [r] at a d
  rw [a,w,← integral_const_mul]
  exact integral_mono (d.const_mul c) f b

end Survival

end KSVacuum.Physical.PW.Micro
