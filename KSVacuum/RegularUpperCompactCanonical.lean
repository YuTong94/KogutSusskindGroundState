import KSVacuum.RegularUpperCompactInitial
import KSVacuum.CoverKernelRunRanges

/-!
# The physical scalar is linear in the chosen circulation time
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

private theorem from_initial {hm : 0 < m} {δ : ℝ} (a₀ : RunPlan N q l m n j)
    (d : RectPlan.Budget (standardWindows m hm) R B β τ D α A ρ c H L y δ)
    (hy : y ≤ 1) (hα : 0 < α) (hc : 0 < c)
    (f : spacing m n z (j+1) ≤ y) (g : δ ≤ q*spacing m n z (j+1))
    (v : δ ≤ l*spacing m n z (j+1))
    (s₀ : Initial ((a₀.run hc sf r₀ small).level 0) z τ D ρ H S G) :
    a₀.Canonical hc sf r₀ small α A ρ G (spacing m n z) :=
  families_of_all d.runs hα hy hc sf r₀ small a₀ z s₀.pos f g v G s₀.invariant s₀.admissible

include l₀ l₁ u' ready ha start in
theorem Clock.canonical :
    (P₀).Canonical h.time sf r₀ small α A ρ G z₀ := by
  have g := s.lengths h l₀ l₁ p u'
  have f := floor_pos h.start h.time
  have x₁ : floorLength x₀ c ≤ a.q*a.b := by linarith only [g.1,f]
  have t₁ : floorLength x₀ c ≤ ((r*k:ℕ):ℝ)*a.b := by linarith only [g.2.2.1,f]
  rw [← a.last] at x₁ t₁
  exact from_initial sf r₀ small P₀ ready.budget h.cap ha h.time
    (a.last.le.trans a.cut.le) x₁ t₁ start

/-- A fixed reference time count obtained solely from the spatial stop. -/
def rate (a : FixedStop m N x y) (hc : 0 < c) (α A : ℝ) (G : Entries) (S : ℝ) :=
  (a.plan a.q_pos ((by decide : 2 ∣ 32).trans a.spatial)).finalRate hc sf r₀ small α A G
    (spacing m (firstPitch m N) (x/N)) (S*N*N) / (c*a.b)

theorem Clock.linear
    (d : (P₀).Canonical h.time sf r₀ small α A ρ G z₀) (S : ℝ) :
    (T₀).leadingScalar α A G z₀ (S*((T₀).level 0).sites) =
      r*t*(a.rate sf r₀ small h.time α A G S) := by
  have e := d.linear (S*N*N)
  have v := (P₀).initial_counts h.time sf r₀ small
  rw [GridRun.leadingScalar,GridLevel.site_count,v.1,v.2.1,
    show S*((N:ℝ)*N*((T₀).level 0).T) = S*N*N*((T₀).level 0).T by ring,e]
  rw [rate,Nat.cast_mul]
  conv_rhs => rw [← s.eq]
  change _ = r*(c*a.b*k)*((P₀).square.finalRate h.time sf r₀ small α A G z₀ (S*N*N) / (c*a.b))
  have e₀ := h.time
  have f₀ := a.cut.pos
  field_simp

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
