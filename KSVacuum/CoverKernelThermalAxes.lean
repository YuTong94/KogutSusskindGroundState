import KSVacuum.CoverKernelThermalPair
import KSVacuum.CoverKernelThermalRecognition

/-!
# The common spatial responses on the two terminal tori
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Slices

open Physical Mesh TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven.Slab.Elliptic Uneven.Slab

open TimeRing Mesh.RunPlan Mesh.MicroSlice
open Uneven Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {N l m n j i : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
namespace ScheduledRun
variable (a : ScheduledRun g l n j) [NeZero N] (v : Mesh.MicroSlice.Parameters m c)
local notation "U₀" => GridRun.level (a.plan.run v.time le_rfl v.rate v.small) (j+1)

def axes : AxisMap (m^(min j j)*n) := (U₀).g

def matrix : Responses (a.axes v) (a.axes v) c := (U₀).D

theorem common_matrix {r : ℕ} (b : ScheduledRun g r n j) : a.matrix v = b.matrix v := rfl

theorem repeats : (a.axes v).Repeats g.L N := by
  have k : (a.axes v).Repeats (g.L*m^(j-j)) N := (U₀).family.east.toRepeats
  rw [last_count] at k
  exact k

theorem grid : CompleteGrid (a.axes v) (a.axes v) c (scale c) v.β :=
  ((a.plan.run v.time le_rfl v.rate v.small).trace_data (Nat.succ_pos _) le_rfl).cover

theorem assignment :
    Assignment (a.matrix v) (rateOf v.β) (matrixPrice (scale c) v.β) (8192*scale c) :=
  ((a.plan.run v.time le_rfl v.rate v.small).trace_data (Nat.succ_pos _) le_rfl).assignment

private theorem action_report {X Y L s k : ℕ} [NeZero X] [NeZero Y] [NeZero L] [NeZero s]
    (u : X = L) (w : Y = s) {f : AxisMap k} (M : Responses f f c) (F : Entries)
    (b : ℝ) (U : Terminal L s) :
    Series.action M F b ((report u w).symm U) =
      Series.action M F b (latticeBonds L s U) := by
  subst L s
  rfl

theorem terminal_energy [NeZero g.L] [NeZero l] (F : Entries) (U : Terminal g.L l) :
    a.terminalEnergy v.time le_rfl v.rate v.small F U =
      Series.action (a.matrix v) F g.b (latticeBonds g.L l U) := by
  let : NeZero (g.L*m^(j-j)) := ⟨(a.plan.spatial_pos _).ne'⟩
  let : NeZero (l*m^(j-j)) := ⟨(a.plan.temporal_pos _).ne'⟩
  exact action_report (last_count (m := m) (j := j) g.L) (last_count (m := m) (j := j) l)
    (a.matrix v) F g.b U

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
