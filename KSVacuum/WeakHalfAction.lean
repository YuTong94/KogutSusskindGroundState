import KSVacuum.WeakHalfSites
import KSVacuum.WeakHalfWords
import KSVacuum.CoverKernelThermalAxes
import KSVacuum.WeakTerminalAction
import KSVacuum.WeakTerminalTest

/-!
# Averaging over the visible gauge coordinates preserves the terminal action estimate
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
  (h : a.Realizes v.time le_rfl v.rate v.small v.α v.A 1 v.H F S D)
include h

theorem Realizes.chart_error
    (Ω : GroupQ) (z : Weak.Coordinates.Space g.pos (Fin l))
    (t : z ∈ Weak.domain g.pos g.coarse (finRotate l) (Weak.TerminalChart.twist Ω) g.b x) :
    Mesh.Round (chartLinks g.pos Ω z) (Mesh.threshold 1 g.b) ∧
    |actionOn g.pos D Ω z - Series.action (a.matrix v) F g.b (chartLinks g.pos Ω z)| ≤
      ThermalCost.baseCharge v*(Fintype.card (Vert g.L g.L l):ℝ)*g.b^4 := by
  have hg := ((domain_iff g.pos g.coarse D g.b h.recognize Ω z t.1).mp t).1
  have b := actionOn_bound g.pos D h.frame_good h.frame_error Ω z hg
  rw [a.terminal_energy v,a.thermal_sites v] at b
  exact ⟨(edge_tests g.pos g.grid.cut.pos Ω z).mpr ((h.recognize Ω z).mp hg),b⟩

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
