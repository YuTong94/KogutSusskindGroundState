import KSVacuum.RegularUpperCompactClock
import KSVacuum.LogThreshold

/-!
# Uniform physical margins for fixed cutoffs
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan
variable {m N l q n j : ℕ} {c x x₀ X y z b u v t : ℝ}

namespace FixedStop

def floorLength (x₀ c : ℝ) := min (x₀/8) (1/(4*c))
def ceilLength (X c : ℝ) := max X (8/c)

theorem floor_pos (h : 0 < x₀) (hc : 0 < c) : 0 < floorLength x₀ c := by
  unfold floorLength
  positivity

theorem ceil_pos (X : ℝ) (hc : 0 < c) : 0 < ceilLength X c :=
  lt_of_lt_of_le (by positivity) (le_max_right _ _)

structure Zone (x₀ c y : ℝ) : Prop where
  start : 0 < x₀
  time : 0 < c
  pos : 0 < y
  cap : y ≤ 1
  fits : 65*y ≤ 4*floorLength x₀ c

theorem zones (h : 0 < x₀) (hc : 0 < c) : Weak.small (Zone x₀ c) := by
  have e := floor_pos h hc
  refine ⟨min (1/2) (4*floorLength x₀ c/65),by positivity,
    (min_le_left _ _).trans_lt (by norm_num),?_⟩
  intro y hy u
  exact ⟨h,hc,hy,(u.trans (min_le_left _ _)).trans (by norm_num),
    by linarith only [u.trans (min_le_right _ _)]⟩

namespace Zone
variable (s : Zone x₀ c y)
include s

theorem room : 64*y < x₀ := by
  have h : floorLength x₀ c ≤ x₀/8 := min_le_left _ _
  linarith only [s.start,s.pos,s.fits,h]

theorem time_room : 32*c*y ≤ 1 := by
  have r := (le_div_iff₀' (show 0 < 4*c by have := s.time;positivity)).mp
    (show floorLength x₀ c ≤ 1/(4*c) from min_le_right _ _)
  linarith only [r,mul_le_mul_of_nonneg_left s.fits s.time.le,mul_pos s.time s.pos]

theorem stops (large : 100 ≤ m) (X : ℝ) :
    ∃ L : ℕ, ∀ {N : ℕ}, L ≤ N → ∀ {x : ℝ}, x₀ ≤ x → x ≤ X →
      Nonempty (FixedStop m N x y) := by
  obtain ⟨K,w⟩ := exists_nat_gt ((m:ℝ)^2*X/y)
  refine ⟨max (32*m) K,?_⟩
  intro N e x h u
  have l := w.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans e))
  exact exists_stop large ((le_max_left _ _).trans e) (s.start.trans_le h) s.pos
    (s.room.trans_le h) ((mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans
      ((div_le_iff₀ s.pos).mp l))

end Zone

theorem first (a : FixedStop m N x y) (hx : 0 < x) :
    m*(x/N) ≤ y := by
  have f := a.plan (by decide : 0 < 2) (dvd_refl _)
  have hN := a.N_pos
  have h : (1:ℝ) ≤ m := by exact_mod_cast a.m_pos
  refine le_trans ?_ a.cut.le
  rw [← a.last,spacing]
  exact mul_le_mul_of_nonneg_right ((show (m:ℝ) ≤ firstPitch m N by exact_mod_cast f.lower).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ h))) (by positivity)

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
