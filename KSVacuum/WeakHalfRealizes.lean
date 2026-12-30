import KSVacuum.WeakHalfBudget
import KSVacuum.WeakHalfAction

/-!
# Half the chart allowance suffices for the actual physical action on either clock
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Slices

open Physical Mesh TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven.Slab.Elliptic Uneven.Slab
open TimeRing Mesh.RunPlan Mesh.MicroSlice
open Weak Twisted
open Weak.TerminalChart

namespace ScheduledRun
variable {N l m n j : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
  {θ : Oscillator.Threshold} {a : ScheduledRun g l n j} [NeZero N]
  {v : Mesh.MicroSlice.Parameters m c} [NeZero g.L] [NeZero l]
  {F : Series.Entries} {S J : ℝ} {D : RestrictedAction (Bond g.L l) x J}


def Realizes.halfWords
    (h : a.Realizes v.time le_rfl v.rate v.small v.α v.A 1 v.H F S D)
    (w : Weak.ChartScale m) (hx : 0 < x) (hu : x ≤ 1) (fine : FineGrid m c x)
    (count : l ≤ 2*θ.periods (c*g.b/x)) (degree : 32 ≤ w.k)
    (price : ThermalCost.required v θ ≤ w.C)
    (Ω : GroupQ) (z : Weak.Coordinates.Space g.pos (Fin l))
    (t : z ∈ Weak.domain g.pos g.coarse (finRotate l) (Weak.TerminalChart.twist Ω) g.b x) :
    Weak.HalfWords w g.b x (actionOn g.pos D Ω z) (Twisted.F g.pos (a.matrix v) g.b Ω z) :=
  let bound := h.chart_error Ω z t
  let sites := vertex_ceiling v hx fine count
  Twisted.halfWords g.pos Ω z w (a.assignment v) h.trace.positive g.grid.cut.pos
    (ThermalCost.spacing g.grid hx fine.log) hu h.power h.valid bound.1 bound.2 g.factors.large t
    (w.dominates g.grid hx fine.log) (ThermalCost.length_bound v θ w fine.log sites price)
    (ThermalCost.residual_bound v θ g.grid w hx hu fine.log (Nat.cast_nonneg _) sites degree price)

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
