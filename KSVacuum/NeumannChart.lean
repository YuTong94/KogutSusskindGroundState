import KSVacuum.NeumannDecoded

/-!
# An analytic matching certificate from the hypotheses on three parents
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann


open ProbabilityTheory Bands
open scoped ENNReal ProbabilityTheory
variable {F Y : Type} [MeasurableSpace F] [MeasurableSpace Y]
    {s : Stage F Y} {τ σ₁ σ₂ : Measure F} {l : ℝ}

/-- Local information to supply for a matching parent triple. The chart,
pin sets and visible gauges may depend on this triple. -/
structure Chart (s : Stage F Y) (τ σ₁ σ₂ : Measure F) (l : ℝ) where
  I : Type
  [fin : Fintype I]
  [eq : DecidableEq I]
  p : I → Prop
  [dp : DecidablePred p]
  q : Free p → Prop
  [dq : DecidablePred q]
  B : Box I
  P : Potential I
  Q : Potential I
  W : Potential I
  G : Hessian.Grid I
  α : ℝ
  c : ℝ
  M : ℝ
  C : ℝ
  R : ℝ
  V : ℝ
  k : ℕ
  b : ℝ
  A : ℝ
  r : ℝ
  compares : Comparison p q B P Q W G α c M C R V k (A*log (1/r)) r
  cutoff : Ready α c M C V k b A r
  positive : 0 < b
  cost : charge α c M C R V k * (Fintype.card I : ℝ) *
      (r^4 + Scales.tail (c*(thin α c M V k b)^2/8) r) ≤ l
  S : Set (I → ℝ)
  U : Set (I → ℝ)
  T : Set (I → ℝ)
  mS : MeasurableSet S
  mU : MeasurableSet U
  mT : MeasurableSet T
  m : I → ℝ
  center : Center B P m
  strict₁ : Source B Q S (fun j : Pins q => j.val.val) (Cube.width (thin α c M V k b) r)
  strict₂ : Source B W U (fun j : Pins p => j.val) (Cube.width (thin α c M V k b) r)
  margin : ∀ j, B.lo j + Cube.width b r ≤ m j ∧ m j + Cube.width b r ≤ B.hi j
  regular : window m (Cube.width b r) Set.univ ⊆ T
  Z : Type
  Λ : Type
  [mz : MeasurableSpace Z]
  [ml : MeasurableSpace Λ]
  ρ : Measure Z
  θ : Measure Λ
  [prob₁ : IsProbabilityMeasure ρ]
  [prob₂ : IsProbabilityMeasure θ]
  f : (Pins q → ℝ) × Z → Y
  g : (Pins p → ℝ) × Λ → Y
  mf : Measurable f
  mg : Measurable g
  source₁ : Decode ((B.law (r⁻¹ • Q.U)).restrict S) σ₁ ρ (left p q) s.left f
  source₂ : Decode ((B.law (r⁻¹ • W.U)).restrict U) σ₂ θ (project p) s.right g
  target : Decode ((B.law (r⁻¹ • P.U)).restrict T) τ (ρ.prod θ) (pair p q) s.band (readPair f g)

namespace Chart
attribute [local instance] fin eq dp dq mz ml prob₁ prob₂

theorem comparison [SFinite σ₂] (d : Chart s τ σ₁ σ₂ l) :
    discount l • (σ₁.prod σ₂).map s.pair ≤ τ.map s.band :=
  decoded d.mf d.mg d.source₁ d.source₂ d.target
    (weaken (two_bands d.compares d.cutoff d.positive d.mS d.mU d.mT d.center
      d.strict₁ d.strict₂ d.margin d.regular) d.cost)

end Chart

end KSVacuum.Neumann
