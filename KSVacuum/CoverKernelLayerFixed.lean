import KSVacuum.CoverKernelLayerAmplitude
import KSVacuum.WeakTerminalPair
import KSVacuum.WeakTerminalClosure
import KSVacuum.FiberComparison

/-!
# From the physical and Gaussian identities to a fixed-twist comparison
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical Quaternion
namespace KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun

open Physical Mesh RunPlan TreeChart
open Uneven.Slab.Elliptic Uneven.Slab

open Weak.TerminalChart
variable {N l m n j k : ℕ} {hm : 1 < m} {x c σ α B δ D A J : ℝ}
  {θ : Oscillator.Threshold} {p : Weak.Constants m θ c} {g : Weak.Split m hm N x}
  {hx : 0 < x} {hδ : 0 < c*g.b/x} {d : Size N}
  (a : ScheduledRun g l n j) [NeZero N] (v : Mesh.MicroSlice.Parameters m c)
  [NeZero g.L] [NeZero l]

/-- The remaining local estimate on the physical tree chart. -/
abbrev accuracy (u : Microscopic.Regular d p g hx hδ l J) :=
  ∀ Ω z, z ∈ Weak.domain g.pos g.coarse (finRotate l) (Weak.TerminalChart.twist Ω) g.b x →
    Weak.HalfWords p.chart g.b x (actionOn g.pos u.terminal Ω z)
      (Twisted.F g.pos (a.matrix v) g.b Ω z)

/-- A normalization proportional to the time length works for every pin
strength. Both the action and its quadratic part use the actual terminal bonds. -/
theorem fixed (u : Microscopic.Regular d p g hx hδ l J) (conv : Weak.Conversion α B δ D A x)
    (hs : conv.steps = range (j+1)) (hb : g.b ≤ x)
    (hC : 3*(8192*scale c)*225 ≤ p.chart.C)
    (hw : a.accuracy v u)
    (hphys : u.inserted σ = exp ((k:ℝ)*conv.physical) *
      Weak.average (fun Ω => Weak.restricted
        (Weak.domain g.pos g.coarse (finRotate l) (Weak.TerminalChart.twist Ω) g.b x)
        (Weak.chartAction g.pos g.coarse σ (c*g.b/x) x (actionOn g.pos u.terminal Ω))))
    (hmass : a.amplitudeLaw v conv.data conv.microscopic k σ) :
    Nonempty (Microscopic.Fixed conv u k σ) := by
  choose O hO using hmass
  refine ⟨⟨finRotate l,Weak.TerminalChart.twist,twist_unit,Twisted.spin,actionOn g.pos u.terminal,
    Twisted.F g.pos (a.matrix v) g.b,actionOn_meas g.pos u.terminal,?_,hw,hphys,
    a.closure v σ,O,?_⟩⟩
  · intro Ω
    exact Twisted.maxwell g.pos Ω (a.repeats v) (a.repeats v) (a.grid v) v.time
      (a.assignment v) (half_pos (half_pos (half_pos v.rate.pos)))
      g.grid.cut.pos hb p.chart.positive.le hC
  · intro Ω
    rw [Weak.Conversion.factor,hs]
    exact hO Ω

end KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun
