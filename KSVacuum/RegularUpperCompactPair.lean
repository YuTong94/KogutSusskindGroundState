import KSVacuum.RegularUpperCompactCircle

/-!
# A single scalar for both unpinned traces
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan
variable {m N l q n j : ℕ} {c x x₀ X y z b u v t : ℝ}

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
namespace FixedStop
open MicroSlice.Tile
variable {a : FixedStop m N x y} {k r : ℕ} (s : a.Clock k c t)
  (h : Zone x₀ c y) (l₀ : x₀ ≤ x) (l₁ : x ≤ X)
  (p : 2 ≤ r) (u' : r ≤ 4)

open Uneven.Slab Uneven.Slab.Elliptic
open scoped ENNReal
variable [NeZero N] {B β : ℝ} (sf : scale c ≤ B) (r₀ : Elliptic.Rate B β)
  (small : 2*β ≤ jointExponent B)
local notation "P₀" => s.plan (lt_of_lt_of_le (by decide : 0 < 2) p)
local notation "T₀" => RunPlan.run P₀ h.time sf r₀ small
local notation "z₀" => spacing m (firstPitch m N) (x/N)

variable {R : ℕ} {τ D α A ρ H L : ℝ}
  (ready : RectPlan.Ready m R a.m_pos B β τ D α A ρ c H L
    y (floorLength x₀ c) (ceilLength X c))
  (ha : 0 < α) (gap : 200 ≤ R) (hρ : 0 < ρ)
local notation "κ₀" => manyRate (standardWindows m a.m_pos) R ρ c B / 2 / 2
local notation "ν₀" => GridLevel.law (GridRun.level T₀ 0)
  (GridLevel.kernelDensity (GridRun.level T₀ 0) (x/N))


local notation "E₀" => logPrice m y (ceilLength X c)
  (pressureBudget (standardWindows m a.m_pos) α A B β ρ H)
local notation "ℒ₀" => faceLossPrice κ₀ * ceilLength X c ^ 3 * y
local notation "Z₀" => GridLevel.kernelMass (GridRun.level T₀ 0) (x/N)

open Physical
variable (half : faceLossPrice (manyRate (standardWindows m a.m_pos) R ρ c B / 2 / 2) *
    ceilLength X c ^ 3 * y ≤ 1/2) (hN : 2 ≤ N) (hm : 1 < m)


include s l₁ ready ha gap hρ half sf r₀ small

theorem Clock.paired :
    ∃ v : ℝ,
      Problem.RegularMass
        ((physicalProblem hN hm (h.start.trans_le l₀) (le_refl 0)).spectrum.Z (2*t/x))
        (2*t*v) E₀ (log 2) ∧
      Problem.RegularMass
        ((physicalProblem hN hm (h.start.trans_le l₀) (le_refl 0)).spectrum.Z (4*t/x))
        (4*t*v) E₀ (log 2) := by
  obtain ⟨G,S,w⟩ := s.initial h l₀ l₁ sf r₀ small ready
  have u : 2 ≤ 4 := by decide
  have a₂ := s.regular_mass h l₀ l₁ le_rfl u sf r₀ small ready ha gap hρ
    (w 2 le_rfl u) half hN hm
  have a₄ := s.regular_mass h l₀ l₁ u le_rfl sf r₀ small ready ha gap hρ
    (w 4 u le_rfl) half hN hm
  refine ⟨a.rate sf r₀ small h.time α A G S,?_⟩
  simpa only [Nat.cast_ofNat] using And.intro a₂ a₄

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
