import KSVacuum.CoverKernelRunAligned
import KSVacuum.RootedJetGridUniform

/-!
# Uniform iteration on the actual blocking plan
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {N q l m n j i : ℕ}

namespace RunPlan
variable {B β τ : ℝ} (hm : 0 < m) (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

attribute [local irreducible] physicalRate physicalCharge depthAt flatExponent uniformCap

/-- One exponent and coefficient cap work for all the admissible temporal
periods and for every retained prefix. The terminal tensor and the
proportionality constant are evaluated at the same spatially determined
reference period. -/
theorem uniform (ratios : WindowRatios (standardWindows m hm) B β)
    (t : 0 < τ) (D : ℝ) :
    ∃ α A, 0 < α ∧ α ≤ τ ∧ 0 ≤ A ∧
      ∀ ρ, 0 < ρ → Weak.small fun b =>
        ∀ {N q l n j : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
          (a : RunPlan N q l m n j) (z : ℝ), 0 < z → (m:ℝ)^j * n * z ≤ b →
        (a.run hc sf r₀ small).Periods (spacing m n z)
          (periodFactor (standardWindows m hm) α A B β) →
        ∀ G, ((a.run hc sf r₀ small).level 0).Invariant G → Series.Admissible G τ D →
          a.Canonical hc sf r₀ small α A ρ G (spacing m n z) := by
  obtain ⟨α,A,p,w,k,h⟩ := uniform_iteration ratios r₀.positive r₀.pos t D
  refine ⟨α,A,p,w,k,?_⟩
  intro ρ pρ
  apply (h ρ pρ).mono
  intro b _ d g N q l n j _ c hc sf a z u v e G inv adm
  have r := g (a.run hc sf r₀ small) (a.uses hc sf r₀ small) _
    (a.spacings hc sf r₀ small z) u v e G inv adm
  have y := g (a.square.run hc sf r₀ small) (a.square.uses hc sf r₀ small) _
    (a.square.spacings hc sf r₀ small z) u v (a.square_periods hc sf r₀ small e)
    G (a.square_initial hc sf r₀ small inv) adm
  exact a.canonical hc sf r₀ small r y p u (v.trans d.le)

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
