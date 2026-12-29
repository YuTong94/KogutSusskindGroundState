import KSVacuum.RootedJetSpanNext

/-!
# Rectangles at each resolution with a common microscopic spatial period
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}

/-- The three counts may vary along the ladder. The spatial axes refer to
the same microscopic rectangle at every level. -/
structure GridLevel (X Y : ℕ) [NeZero X] [NeZero Y] (c B β : ℝ) where
  N : ℕ
  M : ℕ
  T : ℕ
  east_pos : NeZero N
  north_pos : NeZero M
  time_pos : NeZero T
  d : ℕ
  g : AxisMap d
  f : AxisMap d
  D : Responses g f c
  family : PeriodicGrid.Family g f N M X Y c B β

attribute [instance] GridLevel.east_pos GridLevel.north_pos GridLevel.time_pos

structure GridMove (U V : GridLevel X Y c B β) where
  k : ℕ
  w : Window k
  P : Mesh k U.N U.M U.T V.N V.M V.T
  step : P.GridStep U.g U.f V.g V.f X Y c B β
  time : Ordinary P.time

namespace GridMove
variable {U V : GridLevel X Y c B β} (h : GridMove U V)

def transfer (α A : ℝ) : CoverTransfer :=
  h.P.coverStep h.w α A (rateOf β) (matrixPrice B β) B U.D

def Fits (α A : ℝ) : Prop :=
  FitsWindow V.N V.M V.T (depthAt h.w α A (rateOf β) (matrixPrice B β) B)

def tower (p : 0 < α) (b : 0 ≤ A) (sz : h.Fits α A) : LiftTower U.N U.M U.T V.N V.M V.T :=
  h.step.tower h.P h.w p (h.step.input.exponent h.P) (h.step.input.assignment h.P U.D) sz b

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh
