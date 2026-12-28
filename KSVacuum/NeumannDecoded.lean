import KSVacuum.NeumannDecode
import KSVacuum.NeumannTwoBands

/-!
# The comparison after projecting a reconstructed child field
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

open ProbabilityTheory Bands
open scoped ENNReal ProbabilityTheory
variable {F Y : Type} [MeasurableSpace F] [MeasurableSpace Y]
    {s : Stage F Y} {τ σ₁ σ₂ : Measure F} {l : ℝ}
variable {Z Λ : Type} [MeasurableSpace Z] [MeasurableSpace Λ]
  {ρ : Measure Z} {θ : Measure Λ} [SFinite ρ] [SFinite θ]
  {μ ν ξ : Measure (I → ℝ)} [SFinite μ] [SFinite ν] [SFinite ξ]
  {p : I → Prop} {q : Free p → Prop}
  {f : (Pins q → ℝ) × Z → Y} {g : (Pins p → ℝ) × Λ → Y}

/-- The source tests are restrictions before decoding, so their masses
are kept when transporting to the reconstructed fields. -/
theorem decoded [SFinite σ₂] (hf : Measurable f) (hg : Measurable g)
    (a : Decode ν σ₁ ρ (left p q) s.left f)
    (b : Decode ξ σ₂ θ (project p) s.right g)
    (c : Decode μ τ (ρ.prod θ) (pair p q) s.band (readPair f g))
    (h : discount l • ((ν.map (left p q)).prod (ξ.map (project p))) ≤ μ.map (pair p q)) :
    discount l • (σ₁.prod σ₂).map s.pair ≤ τ.map s.band := by
  rw [Stage.pair, ← Measure.map_prod_map σ₁ σ₂ s.ml s.mr,
    a.band (left_measurable p q) s.ml hf, b.band (project_measurable p) s.mr hg,
    c.band (pair_measurable p q) s.mb (readPair_measurable hf hg)]
  exact with_gauges ρ θ h hf hg

end KSVacuum.Neumann
