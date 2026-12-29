import KSVacuum.RegularUpperCompactFaces
import KSVacuum.RegularUpperTailUnion

/-!
# Uniform history loss on compact tori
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

variable {R : ℕ} {τ D α A ρ H L : ℝ}
  (ready : RectPlan.Ready m R a.m_pos B β τ D α A ρ c H L
    y (floorLength x₀ c) (ceilLength X c))
  (ha : 0 < α) (gap : 200 ≤ R) (hρ : 0 < ρ)
local notation "κ₀" => manyRate (standardWindows m a.m_pos) R ρ c B / 2 / 2
local notation "ν₀" => GridLevel.law (GridRun.level T₀ 0)
  (GridLevel.kernelDensity (GridRun.level T₀ 0) (x/N))

include l₀ l₁ u' ready ha gap hρ

theorem Clock.history :
    (ν₀).real ((T₀).passes z₀ ρ (a.j+1) le_rfl)ᶜ ≤
        faceLossPrice (κ₀/2) * ((T₀).level (a.j+1)).sites * Scales.tail (κ₀/2) a.b ∧
      (ν₀).real ((T₀).passes z₀ ρ (a.j+1) le_rfl)ᶜ ≤
        faceLossPrice κ₀ * ceilLength X c ^ 3 * y := by
  have hx := h.start.trans_le l₀
  have hz := div_pos hx (Nat.cast_pos.mpr a.N_pos)
  have seed := ready.seed (x/N) hz (a.first hx)
  have : IsProbabilityMeasure (ν₀) := ((T₀).level 0).kernel_probability hz h.time seed.bound
  have e := s.faces h l₀ l₁ p u' sf r₀ small ready ha gap hρ
  have v := s.volume h l₀ l₁ p u' sf r₀ small
  have w := (P₀).spacings h.time sf r₀ small (x/N)
  have q : 0 < κ₀ := half_pos (half_pos
    (manyRate_pos (standardWindows m a.m_pos) R hρ h.time r₀.positive))
  rw [← a.last] at v
  have b : z₀ (a.j+1) ≤ y := a.last.le.trans a.cut.le
  constructor
  · rw [← a.last]
    exact (T₀).history_loss w hz hρ q (b.trans h.cap) e
  exact ((T₀).history_small w hz hρ q e v).trans (mul_le_mul_of_nonneg_left b
    (mul_nonneg (faceLossPrice_pos q).le (pow_nonneg (ceil_pos X h.time).le 3)))

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
