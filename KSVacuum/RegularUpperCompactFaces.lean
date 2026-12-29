import KSVacuum.RegularUpperCompactLengths
import KSVacuum.RegularUpperTileActual
import KSVacuum.CoverKernelRectReady

/-!
# Face bounds for both compact periods
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan
variable {m N l q n j : ℕ} {c x x₀ X y z b u v t : ℝ}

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

include l₀ l₁ u'

theorem Clock.volume :
    ((T₀).level (a.j+1)).sites * a.b^3 ≤ ceilLength X c ^ 3 := by
  have g := s.lengths h l₀ l₁ p u'
  have d := (P₀).terminal_counts h.time sf r₀ small
  have w := ceil_pos X h.time
  have v := a.cut.pos
  rw [GridLevel.site_count,d.1,d.2.1,d.2.2.1]
  calc
    _ = (a.q*a.b)*(a.q*a.b)*(((r*k:ℕ):ℝ)*a.b) := by ring
    _ ≤ ceilLength X c*ceilLength X c*ceilLength X c :=
      mul_le_mul (mul_le_mul g.2.1 g.2.1 (by positivity) w.le) g.2.2.2 (by positivity)
        (mul_self_nonneg _)
    _ = _ := by ring

variable {R : ℕ} {τ D α A ρ H L : ℝ}
  (ready : RectPlan.Ready m R a.m_pos B β τ D α A ρ c H L
    y (floorLength x₀ c) (ceilLength X c))
  (ha : 0 < α) (gap : 200 ≤ R) (hρ : 0 < ρ)
local notation "κ₀" => manyRate (standardWindows m a.m_pos) R ρ c B / 2 / 2
local notation "ν₀" => GridLevel.law (GridRun.level T₀ 0)
  (GridLevel.kernelDensity (GridRun.level T₀ 0) (x/N))

include ready ha gap hρ

theorem Clock.faces :
    (T₀).FaceBound z₀ ρ κ₀ ν₀ := by
  have hx := h.start.trans_le l₀
  have hz := div_pos hx (Nat.cast_pos.mpr a.N_pos)
  have seed := ready.seed (x/N) hz (a.first hx)
  have br := ready.bracket (x/N) hz (a.first hx) a.b a.cut.pos a.cut.le
  obtain ⟨ax,at₀⟩ := s.bands h l₀ l₁ p u'
  refine (P₀).faces h.time sf r₀ small ready.budget seed ha gap hρ
    (floor_pos h.start h.time).le (ceil_pos X h.time).le ?_ ?_ ?_ ?_
  · rw [a.last]
    exact a.cut.le
  · rw [a.last]
    exact br
  · rw [a.last]
    exact ax
  rw [a.last]
  exact at₀

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
