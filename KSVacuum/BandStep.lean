import KSVacuum.Disintegrate

/-!
# Descent of the two-band comparison

At one level the source is a submeasure of histories passing all strict
tests so far. The target uses the ordinary tests. Both can lose mass at
the next step. A source pair evolves independently.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory
namespace KSVacuum.Bands
variable {T U B C : Type*} [MeasurableSpace T] [MeasurableSpace U]
  [MeasurableSpace B] [MeasurableSpace C]

theorem independent (μ : Measure T) [IsFiniteMeasure μ]
    (κ : Kernel T U) [IsSFiniteKernel κ] :
    (κ ∘ₘ μ).prod (κ ∘ₘ μ) = (κ ∥ₖ κ) ∘ₘ μ.prod μ := by
  have e : Kernel.const Unit (μ.prod μ) = Kernel.const Unit μ ×ₖ Kernel.const Unit μ := by
    ext1
    rw [Kernel.prod_apply]
    rfl
  rw [Measure.comp_eq_comp_const_apply, Measure.comp_eq_comp_const_apply, e,
    Kernel.parallelComp_comp_prod, Kernel.prod_apply]

structure Stage (T B : Type*) [MeasurableSpace T] [MeasurableSpace B] where
  target : Measure T
  source : Measure T
  [finite : IsFiniteMeasure target]
  [finite' : IsFiniteMeasure source]
  left : T → B
  right : T → B
  ml : Measurable left
  mr : Measurable right
  regular : Set T
  strict : Set T
  mreg : MeasurableSet regular
  support : ∀ᵐ t ∂target, t ∈ regular
  support' : ∀ᵐ t ∂source, t ∈ strict

attribute [instance] Stage.finite Stage.finite'

namespace Stage
variable (X : Stage T B)

def band (t : T) := (X.left t, X.right t)
def pair := Prod.map X.left X.right
theorem mb : Measurable X.band := X.ml.prodMk X.mr
theorem mp : Measurable X.pair := X.ml.prodMap X.mr

def Dominates (c : ℝ≥0∞) : Prop :=
  c • (X.source.prod X.source).map X.pair ≤ X.target.map X.band

/-- A uniform comparison for the laws of the child band on each
matching triple of full parent fields. -/
structure Descent (Y : Stage U C) (d : ℝ≥0∞) where
  K : Kernel T U
  J : Kernel T U
  [sfinite : IsSFiniteKernel J]
  target : Y.target = K ∘ₘ X.target
  source : Y.source = J ∘ₘ X.source
  compare : ∀ s ∈ X.strict, ∀ s' ∈ X.strict, ∀ t ∈ X.regular,
    X.band t = X.pair (s,s') →
      d • ((J s).prod (J s')).map Y.pair ≤ (K t).map Y.band

attribute [instance] Descent.sfinite

variable {X} {Y : Stage U C} {c d : ℝ≥0∞}

theorem descend [StandardBorelSpace T] [Nonempty T] [MeasurableEq (B × B)]
    (h : X.Dominates c) (k : X.Descent Y d) : Y.Dominates (c*d) := by
  apply Measure.le_iff.mpr
  intro A ha
  rw [smul_apply, smul_eq_mul, Measure.map_apply Y.mp ha, Measure.map_apply Y.mb ha,
    k.target, k.source, independent, Measure.bind_apply (Y.mp ha) (Kernel.aemeasurable _),
    Measure.bind_apply (Y.mb ha) (Kernel.aemeasurable _)]
  apply integrate_triples X.mb X.mp X.mreg X.support h
    (k.K.measurable_coe (Y.mb ha)) ((k.J ∥ₖ k.J).measurable_coe (Y.mp ha))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae X.support',
    Measure.quasiMeasurePreserving_snd.ae X.support'] with s hs hs' t ht e
  have hl := k.compare s.1 hs s.2 hs' t ht e A
  rw [smul_apply, smul_eq_mul, Measure.map_apply Y.mp ha, Measure.map_apply Y.mb ha] at hl
  rw [Kernel.parallelComp_apply]
  exact hl

theorem rectangle (h : X.Dominates c) {A D : Set B} (ha : MeasurableSet A)
    (hd : MeasurableSet D) :
    c * (X.source (X.left ⁻¹' A) * X.source (X.right ⁻¹' D)) ≤
      X.target (X.band ⁻¹' (A ×ˢ D)) := by
  have he := h (A ×ˢ D)
  rw [smul_apply, smul_eq_mul, Measure.map_apply X.mp (ha.prod hd),
    Measure.map_apply X.mb (ha.prod hd)] at he
  rw [← Measure.prod_prod]
  exact he

end Stage
end KSVacuum.Bands
