import KSVacuum.RegularUpperCompactMargins
import KSVacuum.RegularUpperCompactApart

/-!
# Coarse joining constants independent of the microscopic count
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan
variable {m N l q n j : ℕ} {c x x₀ X y z b u v t : ℝ}

namespace FixedStop

structure FrameBudget (q l D : ℕ) (C δ t ε bill : ℝ) : Prop where
  frame : 1 ≤ C
  pos : 0 < D
  space : 20*D < q
  time : 20*D < l
  strict : 0 < δ
  order : δ ≤ t
  angle : t ≤ 2*π
  curvature : (D:ℝ)^2*δ ≤ 1
  radius : 0 < ε
  small : ε ≤ 1
  cost : ∀ i : ℕ, i ≤ 3*(q*q*l) → Haar.boxLoss ε i ≤ bill
  slope : δ + 72*(C/D)^2 + 4*ε^2 ≤ t/π

end FixedStop

namespace FixedStop
open MicroSlice.Tile
variable {a : FixedStop m N x y} {k r : ℕ} (s : a.Clock k c t)
  (h : Zone x₀ c y) (l₀ : x₀ ≤ x) (l₁ : x ≤ X)
  (p : 2 ≤ r) (u' : r ≤ 4)

variable {C ρ : ℝ}
include s h l₀ l₁ p u'

theorem Clock.card :
    3*((a.q:ℝ)*a.q*(r*k:ℕ)) ≤ 3*maxSites m y (ceilLength X c) := by
  have g := s.lengths h l₀ l₁ p u'
  have v := ceil_pos X h.time
  have e := a.cut.pos
  refine mul_le_mul_of_nonneg_left (a.sites h.pos (by positivity) ?_) (by norm_num)
  calc
    _ = (a.q*a.b)*(a.q*a.b)*(((r*k:ℕ):ℝ)*a.b) := by ring
    _ ≤ ceilLength X c*ceilLength X c*ceilLength X c :=
      mul_le_mul (mul_le_mul g.2.1 g.2.1 (by positivity) v.le) g.2.2.2 (by positivity)
        (mul_self_nonneg _)
    _ = _ := by ring

theorem Clock.frame (u : 1 ≤ C) (tρ : 0 < ρ) (g : ρ ≤ strict C)
    (d : 400*y ≤ ρ * floorLength x₀ c ^ 2) :
    FrameBudget a.q (r*k) (cells (threshold ρ a.b)) C (threshold ρ a.b)
      (threshold 1 a.b) (spare m y) (bill m y (ceilLength X c)) := by
  have pρ := g.trans (strict_le C)
  have e := a.cut.le.trans h.cap
  have q := s.fit h l₀ l₁ p u' tρ pρ d
  have w := (angle_scaled a.cut.pos e tρ pρ).2
  have f := (angle_bounds a.cut.pos e).2
  have v := threshold_pos tρ a.cut.pos
  have b := cell_scale v (w.trans f)
  refine ⟨u,b.1,q.1,q.2,v,w,f.trans (by linarith only [Real.pi_gt_three]),b.2.1,
    spare_pos a.m_pos h.pos,a.spare_le h.cap,?_,a.frame_budget h.pos h.cap tρ g⟩
  intro i e
  exact charge (le_trans (by exact_mod_cast e) (s.card h l₀ l₁ p u'))

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
