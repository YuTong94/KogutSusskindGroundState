import KSVacuum.RegularUpperCompactRead
import KSVacuum.CoverKernelCompactStage

/-!
# Coarsest domination of the actual descending reference laws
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
variable {a : FixedStop m N x y} {k : ℕ} (s : a.Clock k c t)
  (h : Zone x₀ c y) (l₀ : x₀ ≤ x) (l₁ : x ≤ X)
variable [NeZero N] {B β : ℝ} (sf : scale c ≤ B) (r₀ : Elliptic.Rate B β)
  (small : 2*β ≤ jointExponent B)
local notation "P₀" => s.plan (by decide : 0 < 2)
local notation "T₀" => RunPlan.run P₀ h.time sf r₀ small
local notation "z₀" => spacing m (firstPitch m N) (x/N)
local notation "U₀" => GridRun.level T₀ (a.j+1)

variable {ρ α A : ℝ} {d : ℕ} {G : ℕ → Entries} {scalar price price' : ℕ → ℝ}
include l₀ l₁

theorem Clock.domination
    (pρ : 0 < ρ) (g : ρ ≤ strict CoarseFrame.constant)
    (u : 400*y ≤ ρ * floorLength x₀ c ^ 2)
    (target : (T₀).HistorySteps α A 1 z₀ G scalar price)
    (source : (T₀).HistorySteps α A ρ z₀ G scalar price')
    (w : d ≤ (U₀).T/8) :
    ((T₀).stage target source le_rfl
      (Band.read (U₀).N (U₀).M (U₀).T d false)
      (Band.read (U₀).N (U₀).M (U₀).T d true)).Dominates
        (Bands.discount (bill m y (ceilLength X c))) := by
  have f := s.frame h l₀ l₁ le_rfl (by decide : 2 ≤ 4) CoarseFrame.one_le_constant pρ g u
  have e := (P₀).terminal_counts h.time sf r₀ small
  rw [← a.last] at f
  refine f.read (dvd_mul_right _ _) e.1 e.2.1 e.2.2.1 w _ (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · exact (T₀).stage_source target source _ _
  exact (T₀).stage_target target source _ _

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
