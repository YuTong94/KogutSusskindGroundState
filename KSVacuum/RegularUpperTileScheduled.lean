import KSVacuum.RegularUpperTileSampling
import KSVacuum.RegularUpperTileActual
import KSVacuum.CoverKernelRectReady

/-!
# Uniform physical face estimates for both rounded time periods
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal
variable {N l m n j i : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
namespace ScheduledRun
variable (a : ScheduledRun g l n j) [NeZero N] {B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
local notation "t₀" => (a.plan.run hc sf r₀ small)
local notation "s₀" => (spacing m n (x/N))

variable {θ : Oscillator.Threshold} {r : ℕ} (hx : 0 < x) (h : ClockRoom c x)
  (e : l = roundedCount θ c g.b x r) (p : 0 < r) (u : r ≤ 2)
  {R : ℕ} {τ D α A ρ H L : ℝ}
  (ready : RectPlan.Ready m R a.plan.m_pos B β τ D α A ρ c H L
    (x/Weak.R x^2) (lowerLength c*x) (upperLength θ c*x))
  (ha : 0 < α) (gap : 200 ≤ R) (hρ : 0 < ρ)
include hx h e p u ready ha gap hρ

theorem ready_faces :
    (t₀).FaceBound s₀ ρ (manyRate (standardWindows m a.plan.m_pos) R ρ c B / 2 / 2)
      (((t₀).level 0).law (((t₀).level 0).kernelDensity (x/N))) := by
  have pz : 0 < x/N := div_pos hx (Nat.cast_pos.mpr (NeZero.pos _))
  have seed := ready.seed (x/N) pz (a.first_spacing hx)
  have w := ready.bracket (x/N) pz (a.first_spacing hx) g.b g.grid.cut.pos g.grid.cut.le
  have ax := spatial_band θ g.grid hx hc h
  have at₀ := temporal_band θ g.grid hx hc h p u a.last_spacing
  rw [← e] at at₀
  refine a.plan.faces hc sf r₀ small ready.budget seed ha gap hρ
    (mul_nonneg (lowerLength_pos hc).le hx.le) (mul_nonneg (upperLength_pos θ c).le hx.le)
    ?_ ?_ ?_ ?_
  · rw [a.last_spacing]
    exact g.grid.cut.le
  · rw [a.last_spacing]
    exact w
  · rw [a.last_spacing]
    exact ax
  rw [a.last_spacing]
  exact at₀

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
