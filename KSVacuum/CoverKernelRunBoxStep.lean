import KSVacuum.CoverKernelRunPeriods
import KSVacuum.VarianceSymmetryParityTime
import KSVacuum.RootedJetGridSteps

/-!
# Changing the periods of a single grid move
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k N M T n m l N' M' T' n' m' l' : ℕ}

theorem ordinary_axis {p : Partition k N n} {q : Partition k N' n'}
    (u : Ordinary p) (v : Ordinary q) (e : ∀ i, p.axis.t i = q.axis.t i) :
    p.axis = q.axis := by
  apply axis_ext (funext e)
  funext i a
  rw [u,v,e]

variable {X X' : ℕ} [NeZero X] [NeZero X'] {c B β α A z : ℝ} {G : Entries}
  {U V : GridLevel X X c B β} (h : GridMove U V)
  (U' V' : GridLevel X' X' c B β)
  (Q : Mesh h.k U'.N U'.M U'.T V'.N V'.M V'.T)

theorem GridMove.on_period (e : U.axes = U'.axes)
    (x : h.P.east.axis = Q.east.axis) (y : h.P.north.axis = Q.north.axis)
    (r : ∀ t, Q.time.axis.t t = t*h.k) (o : Ordinary Q.time)
    (u : U.Invariant G) (u' : U'.Invariant G) (v : Series.Admissible G α A) (p : 0 < α)
    (sz : h.Fits α A)
    (sz' : FitsWindow V'.N V'.M V'.T (depthAt h.w α A (rateOf β) (matrixPrice B β) B))
    (hz : 0 < z) (uz : z ≤ 1) :
    h.output α A G = Q.parityEntries h.w α A (rateOf β) (matrixPrice B β) B U'.D G ∧
    h.scalar α A G z / V.sites =
      Q.coverScalar h.w α A (rateOf β) (matrixPrice B β) B U'.D G z / V'.sites := by
  have t := h.step.input
  have w := ordinary_axis h.time o (fun i => (t.grids.time i).trans (r i).symm)
  exact common_periods (P := h.P) (Q := Q) h.w U.axes U'.axes e x y w
    U.family.east.toRepeats U.family.north.toRepeats
    U'.family.east.toRepeats U'.family.north.toRepeats
    t.cover t.aspect u.period u'.period v p (t.exponent h.P) (t.assignment h.P U.D)
    u.classical t.rate.positive u.lower sz sz' hz uz

end KSVacuum.Haar.Forest.Rect.Mesh
