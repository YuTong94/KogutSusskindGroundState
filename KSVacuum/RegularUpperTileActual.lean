import KSVacuum.RegularUpperTileFaces
import KSVacuum.CoverKernelRectBracket

/-!
# Unequal-grid face and history bounds for the physical RunPlan
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MicroSlice MicroSlice.Tile MicroSlice.Tile.Local
namespace RunPlan
variable {N q l m n j : ℕ} [NeZero N] {c B β : ℝ} (a : RunPlan N q l m n j)
  (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

theorem schedule : Schedule (a.run hc sf r₀ small) m n := by
  refine ⟨a.initial_pitch hc sf r₀ small,fun _ => a.initial_time,?_⟩
  intro i h b _
  cases i
  · omega
  have u := Nat.lt_of_succ_lt_succ h
  exact ⟨rfl,a.later_space u,a.later_space u,a.later_time u⟩

variable {τ D α A ρ H L b y z U : ℝ} {R : ℕ} {hm : 0 < m}
  (d : RectPlan.Budget (standardWindows m hm) R B β τ D α A ρ c H L b y)
  (seed : RectPlan.Seed B β τ D ρ c z H L y)
  (p : 0 < α) (gap : 200 ≤ R) (hρ : 0 < ρ) (hy : 0 ≤ y) (hU : 0 ≤ U)
  (cap : spacing m n z (j+1) ≤ b)
  (br : RectPlan.Bracket (manyRate (standardWindows m hm) R ρ c B)
    y U z c (spacing m n z (j+1)))
  (x : Band (4*y) U (65*spacing m n z (j+1)) z N)
  (t₁ : Band (4*y) U (65*spacing m n z (j+1)) z (l*n*m^j))
include d seed p gap hρ hy hU cap br x t₁

theorem faces :
    (a.run hc sf r₀ small).FaceBound (spacing m n z) ρ
      (manyRate (standardWindows m hm) R ρ c B/2/2)
      (((a.run hc sf r₀ small).level 0).law (((a.run hc sf r₀ small).level 0).kernelDensity z)) := by
  obtain ⟨E,v,w,k⟩ := br
  have y' : y ≤ 2*y := by linarith
  have e : 4*y = 2*(2*y) := by ring
  rw [e] at w x t₁
  have u : Region m n c z ρ (2*(2*y)) U E :=
    ⟨a.large,a.lower,a.upper,hc,seed.pos,hρ,seed.bound,by positivity,hU,v,w⟩
  exact RectPlan.individual hc sf r₀ small u (d.enlarge y') (seed.enlarge y') p gap
    (a.schedule hc sf r₀ small) (a.spacings hc sf r₀ small z) cap k x x t₁

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
