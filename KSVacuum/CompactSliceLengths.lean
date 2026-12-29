import KSVacuum.CompactSlicePlan
import KSVacuum.RegularUpperCompactCosts
import KSVacuum.RegularUpperPressureRun

/-!
# Simultaneous strict and ordinary cutoffs after fixing the first trace price
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice.Parameters

open Physical Uneven.Slab Uneven.Slab.Elliptic FixedStop Real
variable {m N J : ℕ} {c x₀ X x y z ρ ε C : ℝ} (p : Parameters m c)

def tracePrice (X y : ℝ) := logPrice m y (ceilLength X c)
  (pressureBudget (standardWindows m p.positive) p.α p.A (scale c) p.β 1 p.H)

structure Cutoffs (x₀ X : ℝ) (J : ℕ) (ρ : ℝ) where
  y : ℝ
  z : ℝ
  first : p.Usable x₀ X J 1 y
  regular : p.Usable x₀ X J 1 z
  tight : p.Usable x₀ X J ρ z
  before : z ≤ y
  rare : p.loss X J ρ * z ≤ required (p.tracePrice X y) x₀

theorem cutoffs (h : 0 < x₀) (g : 200 ≤ J) (v : 0 < ρ)
    {Q : ℝ → Prop} (q : Weak.small Q) :
    ∃ s : p.Cutoffs x₀ X J ρ, Q s.z := by
  obtain ⟨y,u,_,a⟩ := p.usable (X := X) h g zero_lt_one
  have loss := p.eventual_loss (X := X) (J := J) v (required_pos (p.tracePrice X y) x₀)
  obtain ⟨z,t,_,d⟩ := (p.usable (X := X) h g zero_lt_one).and
    ((p.usable (X := X) h g v).and (loss.and q))
  obtain ⟨b,w,e,f⟩ := d (min y z) (lt_min u t) (min_le_right _ _)
  exact ⟨⟨y,min y z,a y u le_rfl,b,w,min_le_left _ _,e⟩,f⟩

theorem Usable.walk {p : Parameters m c} (b : p.Usable x₀ X J ρ y)
    (a : FixedStop m N x y) (h : x₀ ≤ x) : 36 * (x/N*c) ≤ 1 := by
  have t := b.zone.start.trans_le h
  have n := a.N_pos
  have u : (2:ℝ) ≤ m := by exact_mod_cast (by have := a.large; omega : 2 ≤ m)
  have w : 2 * (x/N) ≤ y :=
    (mul_le_mul_of_nonneg_right u (by positivity)).trans (a.first t)
  have e := p.time
  linarith only [mul_le_mul_of_nonneg_left w e.le,b.zone.time_room,mul_pos b.zone.pos e]

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice.Parameters
