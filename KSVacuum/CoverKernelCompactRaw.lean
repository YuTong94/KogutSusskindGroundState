import KSVacuum.CoverKernelCompactChange
import KSVacuum.CoverKernelCompactClock
import KSVacuum.RegularUpperCompactWeight

/-!
# The compact stopped ring as a bounded change of its fine stage
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open Physical Slices RunPlan MicroSlice.Tile
namespace FixedStop.Clock

variable {m N k r : ℕ} {x c t x₀ X y : ℝ} {a : FixedStop m N x y}
  (s : a.Clock k c t) [NeZero N] (h : Zone x₀ c y) (l₀ : x₀ ≤ x) (l₁ : x ≤ X)
  (p : 2 ≤ r) (u' : r ≤ 4) {B β : ℝ}
  (sf : scale c ≤ B) (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
local notation "P₀" => s.plan (lt_of_lt_of_le (by decide : 0 < 2) p)
local notation "T₀" => RunPlan.run P₀ h.time sf r₀ small
local notation "z₀" => spacing m (firstPitch m N) (x/N)
local notation "e₀" => s.record h p sf r₀ small

variable {R : ℕ} {τ D α A ρ H L : ℝ}
  (ready : RectPlan.Ready m R a.m_pos B β τ D α A ρ c H L
    y (floorLength x₀ c) (ceilLength X c))
  (ha : 0 < α) (gap : 200 ≤ R) (hρ : 0 < ρ)
  (hN : 2 ≤ N) (hm : 1 < m)
local notation "L₀" => Projection.fineLaw hN hm (h.start.trans_le l₀) (le_refl 0)
  (Slices.micro_pos (N := N) h.time) r s.inside

variable {G : Entries} {S : ℝ}
  (start : Initial (((s.plan (zero_lt_two.trans_le p)).run h.time sf r₀ small).level 0)
    (x/N) τ D ρ H S G)

local notation "C₀" => GridRun.leadingScalar T₀ α A G z₀
  (S * GridLevel.sites (GridRun.level T₀ 0))

include l₀ l₁ u' ready ha start

theorem raw_change {E : ℝ} (e : raw m a.m_pos y (ceilLength X c) α A B β ρ H ≤ E) :
    let d := s.canonical h l₀ l₁ p u' sf r₀ small ready ha start
    ∃ f : Bands.Change (d.actual.steps.lawAt 0)
      ((L₀).restrict ((e₀) ⁻¹' (T₀).passes z₀ ρ (a.j+1) le_rfl)) C₀ E,
      f.decode = (e₀).symm := by
  intro d
  have m : Measurable (((T₀).level 0).kernelDensity (x/N)) :=
    MicroSlice.limit_borel start.pos h.time start.bound
  exact d.actual.steps.change (s.measured h l₀ p sf r₀ small hN hm start.bound)
    start.pos ((P₀).uses h.time sf r₀ small) m start.nonneg start.expansion
    (fun V => (s.weight h l₀ l₁ p u' sf r₀ small ready ha start V).trans e)

end FixedStop.Clock

end KSVacuum.Haar.Forest.Rect.Mesh
