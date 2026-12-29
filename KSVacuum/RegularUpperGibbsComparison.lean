import KSVacuum.RegularUpperGibbsConditional
import KSVacuum.RegularUpperGibbsData
import KSVacuum.RegularUpperGibbsRetained
import KSVacuum.CoarseFrameBandChart

/-!
# The one-step overlap bound for the retained physical kernels
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open Neumann MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A ρ z S W W' : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

namespace GridMove


variable {h : GridMove U V} {r R pad : ℕ} {x y u : V.Links} {cost : ℝ}
  (target : h.HistoryStep α A 1 z G F S W)
  (source : h.HistoryStep α A ρ z G F S W')

variable (a : h.BandData α A ρ z G r x y u cost)

include a

theorem BandData.comparison (hz : 0 < z)
    (s : ∀ t, h.P.time.axis.t t = t*h.k) (g : Band.Room h.k U.T V.T r R pad)
    (hx : x ∈ V.good ρ (h.k*z)) (hy : y ∈ V.good ρ (h.k*z)) (hu : u ∈ V.good 1 (h.k*z))
    (e₁ : u ∘ Band.read V.N V.M V.T R false = x ∘ Band.read V.N V.M V.T R false)
    (e₂ : u ∘ Band.read V.N V.M V.T R true = y ∘ Band.read V.N V.M V.T R true) :
    AtCost target source r x y u cost := by
  have t₁ := source.gibbs_retained hx hz a.carrier a.eq₁
  have t₂ := source.gibbs_retained hy hz a.carrier a.eq₂
  have t₀ := target.gibbs_retained hu hz a.carrier a.eq₀
  have chart := Band.chart h.P h.w (conditional target source r x u) rfl rfl
    s (straight_count (h := h) s) g (target.domain hu) e₁ e₂
    a.compares a.cutoff a.positive a.bill
    (h.P.tube_measurable x h.w (source.domain hx) _)
    (h.P.tube_measurable y h.w (source.domain hy) _)
    (h.P.tube_measurable u h.w (target.domain hu) _)
    a.center a.strict₁ a.strict₂ a.margin a.regular t₁ t₂ t₀
  exact chart.comparison

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh
