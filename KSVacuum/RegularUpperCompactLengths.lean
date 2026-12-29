import KSVacuum.RegularUpperCompactZone
import KSVacuum.CoverKernelRectBand

/-!
# Both sampled periods are kept in the same reflection band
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

include s h l₀ l₁ p u'

theorem Clock.lengths :
    4*floorLength x₀ c ≤ a.q*a.b ∧ a.q*a.b ≤ ceilLength X c ∧
    8*floorLength x₀ c ≤ ((r*k:ℕ):ℝ)*a.b ∧ ((r*k:ℕ):ℝ)*a.b ≤ ceilLength X c := by
  obtain ⟨low,high⟩ := a.width (h.start.trans_le l₀)
  have f : floorLength x₀ c ≤ x₀/8 := min_le_left _ _
  have g := (le_div_iff₀' (show 0 < 4*c by have := h.time;positivity)).mp
    (show floorLength x₀ c ≤ 1/(4*c) from min_le_right _ _)
  have e : c*(((r*k:ℕ):ℝ)*a.b) = r*t := by rw [Nat.cast_mul,← s.eq];ring
  have d : 2 ≤ (r:ℝ)*t :=
    (show 2 ≤ (r:ℝ) by exact_mod_cast p).trans (le_mul_of_one_le_right
      (Nat.cast_nonneg r) s.low)
  have w : (r:ℝ)*t ≤ 4*2 := mul_le_mul (by exact_mod_cast u') s.high
    (zero_le_one.trans s.low) (by norm_num)
  refine ⟨by linarith only [low,f,l₀],high.trans (l₁.trans (le_max_left _ _)),?_,?_⟩
  · apply le_of_mul_le_mul_left _ h.time
    linarith only [g,e,d]
  refine le_trans ?_ (le_max_right _ _)
  apply (le_div_iff₀' h.time).mpr
  linarith only [w,e]

omit s h l₀ l₁ p u' in
theorem ticks (a : FixedStop m N x y) (l : ℕ) :
    ((l*firstPitch m N*m^a.j:ℕ):ℝ)*(x/N) = l*a.b := by
  rw [← a.last,spacing,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  ring

theorem Clock.bands :
    Band (4*floorLength x₀ c) (ceilLength X c) (65*a.b) (x/N) N ∧
    Band (4*floorLength x₀ c) (ceilLength X c) (65*a.b) (x/N)
      (r*k*firstPitch m N*m^a.j) := by
  have d := s.lengths h l₀ l₁ p u'
  unfold Band
  rw [a.ticks,mul_div_cancel₀ _ (Nat.cast_pos.mpr a.N_pos).ne']
  have f : floorLength x₀ c ≤ x₀/8 := min_le_left _ _
  exact ⟨⟨by linarith only [f,h.fits,a.cut.le,l₀],l₁.trans (le_max_left _ _)⟩,
    by linarith only [d.2.2.1,h.fits,a.cut.le],d.2.2.2⟩

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
