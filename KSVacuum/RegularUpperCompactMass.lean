import KSVacuum.RegularUpperCompactCanonical
import KSVacuum.RegularUpperCompactHistory
import KSVacuum.RegularUpperCompactCosts
import KSVacuum.RegularUpperCompactFirst

/-!
# Uniform trace control centered on the common physical scalar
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

variable {G : Entries} {S : ℝ}
  (start : Initial (((s.plan (zero_lt_two.trans_le p)).run h.time sf r₀ small).level 0)
    (x/N) τ D ρ H S G)

local notation "E₀" => logPrice m y (ceilLength X c)
  (pressureBudget (standardWindows m a.m_pos) α A B β ρ H)
local notation "ℒ₀" => faceLossPrice κ₀ * ceilLength X c ^ 3 * y
local notation "Z₀" => GridLevel.kernelMass (GridRun.level T₀ 0) (x/N)

variable (half : faceLossPrice (manyRate (standardWindows m a.m_pos) R ρ c B / 2 / 2) *
    ceilLength X c ^ 3 * y ≤ 1/2)
include l₀ l₁ u' ready ha gap hρ start half

theorem Clock.log_mass :
    |log Z₀ - r*t*(a.rate sf r₀ small h.time α A G S)| ≤ E₀ := by
  have d := s.canonical h l₀ l₁ p u' sf r₀ small ready ha start
  have w := d.withMoments ha start.pos ready.budget.moments (a.last.le.trans a.cut.le)
  have f := s.history h l₀ l₁ p u' sf r₀ small ready ha gap hρ
  have m : Measurable (((T₀).level 0).kernelDensity (x/N)) :=
    MicroSlice.limit_borel start.pos h.time start.bound
  have u : ((T₀).level 0).partition (((T₀).level 0).kernelDensity (x/N)) ≠ ⊤ :=
    GridLevel.density_finite (MicroSlice.controlled_kernel start.pos h.time start.bound) start.pos h.time
  have e := w.log_partition ((P₀).uses h.time sf r₀ small) m start.nonneg start.expansion u
    (f.2.trans half)
  rw [s.linear h p sf r₀ small d S,a.last] at e
  exact e.trans (a.price h.pos ((T₀).level (a.j+1)).sites_nonneg
    (s.volume h l₀ l₁ p u' sf r₀ small) pressureBudget_pos.le (a.cut.le.trans h.cap))

theorem Clock.firstScale :
    Transfer.FirstScale Z₀ (r*t*(a.rate sf r₀ small h.time α A G S)) E₀ (log 2) 0 := by
  have : IsProbabilityMeasure (ν₀) :=
    ((T₀).level 0).kernel_probability start.pos h.time start.bound
  have f := s.history h l₀ l₁ p u' sf r₀ small ready ha gap hρ
  exact first_of_loss ((T₀).passes_measurable _ _ le_rfl) (f.2.trans half)
    (((T₀).level 0).kernelMass_pos start.pos h.time start.bound)
    (s.log_mass h l₀ l₁ p u' sf r₀ small ready ha gap hρ start half)

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
