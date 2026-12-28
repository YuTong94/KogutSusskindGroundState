import KSVacuum.ScorePath

/-!
# Normalized comparison from directional derivative and covariance bounds
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

namespace ScorePath
variable (p q : ScorePath Ω)

def Control (ρ : Measure Ω) (L : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∃ D E : ℝ, E + D ≤ L ∧
    (∀ z, |q.G t z - p.G t z| ≤ D) ∧
    (∀ u ∈ Icc (-1:ℝ) 0, |p.cov q ρ t u| ≤ E)

theorem oscillation [IsFiniteMeasure ρ] [NeZero ρ] (h : p.Control q ρ L) :
    |(p.partition ρ 1 - q.partition ρ 1) - (p.partition ρ 0 - q.partition ρ 0)| ≤ L := by
  apply Cube.segment (f := fun t => p.partition ρ t - q.partition ρ t)
    (f' := fun t => p.mean ρ t - q.mean ρ t)
    (fun t ht => (p.diff ht).sub (q.diff ht))
  intro t ht
  obtain ⟨D,E,k,a,b⟩ := h t ht
  rw [abs_sub_comm]
  exact (p.compare q ht a b).trans k

end ScorePath
namespace Potential
variable (p q : Potential (I × Ω))

def Local (ρ : Measure Ω) (L : ℝ) :=
  ∀ i j : I, ∃ a b : ScorePath Ω, a.F 0 = (p.sectionAt i).F ∧
    a.F 1 = (p.sectionAt j).F ∧ b.F 0 = (q.sectionAt i).F ∧
    b.F 1 = (q.sectionAt j).F ∧ a.Control b ρ L

variable [IsFiniteMeasure ρ] [NeZero ρ]
    {p q : Potential (I × Ω)}

theorem Local.near {P Q : PinLaw μ} {C K : ℝ}
    (h : p.Local q ρ L)
    (hp : ∀ i, P.logp i = (p.reduce ρ).F i - C)
    (hq : ∀ i, Q.logp i = (q.reduce ρ).F i - K) : P.Near Q L := by
  intro i j
  obtain ⟨a,b,h₀,h₁,k₀,k₁,hc⟩ := h i j
  have e := (abs_le.mp (a.oscillation b hc)).2
  simp only [ScorePath.partition,h₀,h₁,k₀,k₁] at e
  rw [hp,hp,hq,hq]
  change (p.reduce ρ).F j - (q.reduce ρ).F j -
    ((p.reduce ρ).F i - (q.reduce ρ).F i) ≤ L at e
  linarith

end Potential
end KSVacuum.Bands
