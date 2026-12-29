import KSVacuum.RegularActionThreshold
import KSVacuum.RootedJetGridIteration

/-!
# Uniform cell trace hypotheses along each nonempty run
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open Finset Real
variable {X Y n i : ℕ} [NeZero X] [NeZero Y] {c B β α A C ρ : ℝ}
  {U V : GridLevel X Y c B β} (t : GridRun X Y c B β n)
  {G : Entries} {z : ℕ → ℝ}

structure GridLevel.TraceData (U : GridLevel X Y c B β) : Prop where
  cover : CompleteGrid U.g U.f c B β
  aspect : 0 < c
  rate : Elliptic.Rate B β
  assignment : Assignment U.D (rateOf β) (matrixPrice B β) (8192*B)

theorem GridMove.trace_input (h : GridMove U V) : U.TraceData :=
  ⟨h.step.input.cover,h.step.input.aspect,h.step.input.rate,h.step.input.assignment h.P U.D⟩

theorem GridMove.trace_output (h : GridMove U V) : V.TraceData :=
  ⟨h.step.cover,h.step.input.aspect,h.step.input.rate,
    V.D.assignment h.step.cover h.step.input.aspect h.step.input.scale_bound
      h.step.input.rate h.step.test⟩

theorem GridRun.trace_data (a : 0 < n) (b : i ≤ n) : (t.level i).TraceData := by
  cases i with
  | zero => exact (t.move 0 a).trace_input
  | succ i => exact (t.move i b).trace_output

variable (d : U.TraceData)
include d

theorem GridLevel.TraceData.positive : 0 < rateOf β :=
  half_pos (half_pos (half_pos d.rate.pos))

theorem GridLevel.TraceData.action {b : ℝ} (p : 0 < α) (a : Series.Admissible G α A)
    (q : 0 < b) (h : ReadyBounds α A B β ρ b) (x : U.Links) (w : x ∈ U.good ρ b) :
    RegularAction.coefficient (8192*B) * wilson x / b - correctionPrice α A * U.sites ≤
      U.energy G b x := by
  have r : Round x (threshold ρ b) := w
  exact action_lower x U.family.east.toRepeats U.family.north.toRepeats d.cover d.aspect
    d.assignment d.positive r.chordal p a (mul_pos (by norm_num) d.rate.positive)
    h.2.2 q h.1

end KSVacuum.Haar.Forest.Rect.Mesh
