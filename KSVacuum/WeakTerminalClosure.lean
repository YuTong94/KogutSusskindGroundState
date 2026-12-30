import KSVacuum.WeakTerminalSheets
import KSVacuum.CoverKernelThermalAxes
import KSVacuum.FreeAction

/-!
# Measurability of the physical free integral at fixed closure
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun

open Mesh TreeChart
open Uneven.Slab.Elliptic Uneven.Slab
variable {N l m n j : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
  (a : ScheduledRun g l n j) [NeZero N] (v : Mesh.MicroSlice.Parameters m c)
  [NeZero g.L] [NeZero l]

theorem closure_meas (α : ℝ) :
    Measurable (fun Ω => ∫ z, Weak.density (Weak.freeAction g.pos g.coarse α (c*g.b/x) x
      (Twisted.F (n := l) g.pos (a.matrix v) g.b Ω)) z) := by
  have y : 0 < rateOf v.β := half_pos (half_pos (half_pos v.rate.pos))
  have m : Continuous (fun t : GroupQ × Weak.Coordinates.Space g.pos (Fin l) =>
      Weak.freeAction g.pos g.coarse α (c*g.b/x) x
        (Twisted.F g.pos (a.matrix v) g.b t.1) t.2) :=
    (Twisted.F_joint g.pos (a.assignment v) y g.b).add
      ((Weak.linearPin_continuous g.pos g.coarse α (c*g.b/x) x).comp continuous_snd)
  exact (m.neg.measurable.exp.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem closure (α : ℝ) :
    AEStronglyMeasurable (fun Ω => ∫ z, Weak.density (Weak.freeAction g.pos g.coarse α
      (c*g.b/x) x (Twisted.F (n := l) g.pos (a.matrix v) g.b Ω)) z) probability :=
  (a.closure_meas v α).aestronglyMeasurable

end KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun
