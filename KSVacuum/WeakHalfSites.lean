import KSVacuum.WeakHalfPrices

/-!
# The same terminal site count governs both the matrix moment and the thermal error
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Slices

open Physical Mesh TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven.Slab.Elliptic Uneven.Slab
open TimeRing Mesh.RunPlan Mesh.MicroSlice
open Weak Twisted

namespace ScheduledRun
variable {N l m n j : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
  {θ : Oscillator.Threshold} (a : ScheduledRun g l n j) [NeZero N]
  (v : Mesh.MicroSlice.Parameters m c) [NeZero g.L] [NeZero l]

theorem thermal_sites :
    a.thermalError v.time le_rfl v.rate v.small v.α v.A 1 v.H =
      ThermalCost.baseCharge v*(Fintype.card (Vert g.L g.L l):ℝ)*g.b^4 := by
  have e := a.plan.terminal_counts v.time le_rfl v.rate v.small
  rw [thermalError,GridLevel.site_count,e.1,e.2.1,e.2.2.1]
  simp [ThermalCost.baseCharge,Vert,ZMod.card,mul_assoc]

omit [NeZero N] in
include v in
theorem vertex_ceiling (hx : 0 < x) (fine : FineGrid m c x)
    (count : l ≤ 2*θ.periods (c*g.b/x)) :
    (Fintype.card (Vert g.L g.L l):ℝ) ≤ ThermalCost.vertices m c θ*R x^6 := by
  have e : Fintype.card (Vert g.L g.L l) = g.L^2*l := by
    simp [Vert,ZMod.card,pow_two,mul_assoc]
  rw [e]
  exact g.grid.vertex_bound θ hx v.time (fine.small v.time hx g) count

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
