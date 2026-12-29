import KSVacuum.RegularUpperCompactRaw
import KSVacuum.RegularUpperCompactCanonical

/-!
# One bound for strict and ordinary path weights on the chosen stop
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

include l₀ l₁ u' ready ha start

theorem Clock.weight (V : ((T₀).level (a.j+1)).Links) :
    |((T₀).level (a.j+1)).energy ((T₀).lists α A G (a.j+1)) (z₀ (a.j+1)) V| +
        4 * (H + windowCharge (standardWindows m a.m_pos) α A B β ρ) *
          ((T₀).level (a.j+1)).sites * z₀ (a.j+1)^4 ≤
      raw m a.m_pos y (ceilLength X c) α A B β ρ H := by
  have d := s.canonical h l₀ l₁ p u' sf r₀ small ready ha start
  have v := s.volume h l₀ l₁ p u' sf r₀ small
  have g := (d.actual.valid (a.j+1) le_rfl).2
  have e := (T₀).trace_data (Nat.succ_pos _) le_rfl
  rw [a.last]
  exact raw_bound a h.pos h.cap v e ha g ρ start.nonneg V

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
