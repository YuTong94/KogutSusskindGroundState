import KSVacuum.CoverKernelRunLength

/-!
# Time-independent iteration in the two terminal ranges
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
variable {B β τ D α A ρ b y : ℝ}

/-- Both the actual and reference periods are covered by the same
threshold determined in advance of the rectangle and the count list. -/
def Families (m : ℕ) (B β τ D α A ρ b y : ℝ) : Prop :=
  ∀ {N q l n j : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
    (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
    (a : RunPlan N q l m n j) (z : ℝ), 0 < z → spacing m n z (j+1) ≤ b →
    y ≤ q * spacing m n z (j+1) → y ≤ l * spacing m n z (j+1) →
    ∀ G, ((a.run hc sf r₀ small).level 0).Invariant G → Series.Admissible G τ D →
      a.Canonical hc sf r₀ small α A ρ G (spacing m n z)

theorem families_of_all {hm : 0 < m}
    (h : AllRuns (standardWindows m hm) B β τ D α A ρ b y)
    (p : 0 < α) (r : b ≤ 1) : Families m B β τ D α A ρ b y := by
  intro N q l n j _ c hc sf r₀ small a z u v e f G inv adm
  have d := h (a.run hc sf r₀ small) (a.uses hc sf r₀ small) _
    (a.spacings hc sf r₀ small z) u v (a.final_length hc sf r₀ small e f) G inv adm
  have g := h (a.square.run hc sf r₀ small) (a.square.uses hc sf r₀ small) _
    (a.square.spacings hc sf r₀ small z) u v (a.square.final_length hc sf r₀ small e e)
    G (a.square_initial hc sf r₀ small inv) adm
  exact a.canonical hc sf r₀ small d g p u (v.trans r)

theorem canonical_ranges {hm : 0 < m} (ratios : WindowRatios (standardWindows m hm) B β)
    (r₀ : Elliptic.Rate B β) (t : 0 < τ) (D : ℝ) :
    ∃ α A, 0 < α ∧ α ≤ τ ∧ 0 ≤ A ∧
      ∀ ρ, 0 < ρ → ∀ δ, 0 < δ →
        Weak.small (fun b => Families m B β τ D α A ρ b δ) ∧
        Weak.small (fun x => Families m B β τ D α A ρ (x / (Weak.R x)^2) (δ*x)) := by
  obtain ⟨α,A,p,d,k,h⟩ := both_ranges ratios r₀.positive r₀.pos t D
  refine ⟨α,A,p,d,k,?_⟩
  intro ρ pρ δ v
  obtain ⟨u,w⟩ := h ρ pρ δ v
  constructor
  · exact u.mono fun _ _ e h₀ => families_of_all h₀ p e.le
  apply (w.and (Weak.log_large 0)).mono
  intro x hx e r
  exact families_of_all r.1 p ((spacing_le_size x ((le_max_left ..).trans r.2) hx).trans e.le)

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
