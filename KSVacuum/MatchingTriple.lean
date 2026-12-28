import KSVacuum.PinReadout

/-!
# One matching triple of reconstruction charts

The charts may depend on the full parent triple. The target and two
sources reconstruct the requested child bands from the same labels.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

open scoped Potential
variable {U B : Type} [MeasurableSpace U] [MeasurableSpace B]
    {Y : Stage U B} {τ σ σ' : Measure U} {l : ℝ}

structure Triple (Y : Stage U B) (τ σ σ' : Measure U) (l : ℝ) where
  I : Type
  J : Type
  Ω : Type
  [mi : MeasurableSpace I]
  [mj : MeasurableSpace J]
  [mo : MeasurableSpace Ω]
  μ : Measure I
  ν : Measure J
  ρ : Measure Ω
  [fi : IsFiniteMeasure μ]
  [fj : IsFiniteMeasure ν]
  [fo : IsFiniteMeasure ρ]
  [pi : NeZero μ]
  [pj : NeZero ν]
  [po : NeZero ρ]
  p : Reconstruction μ ν ρ τ
  g : Reconstruction μ ν ρ σ
  k : Reconstruction μ ν ρ σ'
  f : I → B
  r : J → B
  mf : Measurable f
  mr : Measurable r
  left : ∀ z ∈ g.test, Y.left (g.decode z) = f z.1.1
  right : ∀ z ∈ k.test, Y.right (k.decode z) = r z.1.2
  target : ∀ z ∈ p.test, Y.band (p.decode z) = (f z.1.1,r z.1.2)
  D : ℝ
  E : ℝ
  L : ℝ
  loss : D + E + L ≤ l
  first : ∀ j v, (p.energy.leftEnergy j).Local (g.energy.leftEnergy v) ρ D
  second : p.energy.rightEnergy.Local k.energy.rightEnergy (μ.prod ρ) E
  window : ∀ i j, (∃ y z, ((i,y),z) ∈ g.test) → (∃ x z, ((x,j),z) ∈ k.test) →
    Nonempty (Window ((p.energy.sectionAt (i,j)).law ρ)
      ((fun z => ((i,j),z)) ⁻¹' p.test) L)

namespace Triple
attribute [local instance] mi mj mo fi fj fo pi pj po
variable (t : Triple Y τ σ σ' l)

theorem compatible : t.p.pins.Compatible t.g.pins t.k.pins t.D t.E t.L := by
  exact t.p.energy.compatible t.μ t.ν t.ρ t.p.meas t.g.energy t.k.energy
    t.g.meas t.k.meas t.first t.second (fun i j a b =>
      (t.window i j a b).elim fun w => w.regular)

include t in
theorem comparison [SFinite σ'] :
    discount l • (σ.prod σ').map Y.pair ≤ τ.map Y.band := by
  rw [Stage.pair,← Measure.map_prod_map _ _ Y.ml Y.mr,
    t.g.read Y.ml (t.mf.comp measurable_fst) t.left,
    t.k.read Y.mr (t.mr.comp measurable_snd) t.right,
    t.p.read Y.mb (t.mf.prodMap t.mr) t.target]
  apply le_trans _ (t.compatible.labels t.mf t.mr)
  intro A
  simp only [smul_apply,smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg t.loss))) _

end Triple
end KSVacuum.Bands
