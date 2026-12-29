import KSVacuum.RectNeumannCube
import KSVacuum.RegularUpperGibbsData
import KSVacuum.RectMarginUniform

/-!
# Admissible one-step data give the effective Neumann fields for either threshold
-/

noncomputable section
open Filter Topology Metric
open scoped Classical ContDiff NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open Hessian Hessian.Coordinates Real
variable {X Y k r R pad : ℕ} [NeZero X] [NeZero Y]
  {c B β α A ρ z a d : ℝ} {U V : GridLevel X Y c B β} {h : GridMove U V}
  {G F : Entries} {S W W' : ℝ} {x y u : V.Links}

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
  cubeRadius freeRadius zLimit variationBound rowCost actionBound extractionDepth marginDepth

namespace GridMove
variable (s : Series.Admissible G α A) (p : 0 < α) (t : ClassicalSymmetry G)
  (l : RatioOK h.k (ratePrice B β)) (v : 0 < ρ)
  (m : h.Room α A z)
  (b : Ready h.w α A (rateOf β) (matrixPrice B β) B ρ z)
  (w : h.HistoryStep α A ρ z G F S W)

theorem Room.margin (j : h.Room α A z) :
    FitsWindow V.N V.M V.T (marginDepth h.w α A (rateOf β) (matrixPrice B β) B z) := by
  unfold Room extractionDepth at j
  exact j.mono (le_max_left ..)

theorem Room.size (j : h.Room α A z) : h.Fits α A := by
  have g := j.margin
  unfold marginDepth at g
  exact g.mono (le_max_left ..)

include s p t l v m b w in
theorem local_field (a : 0 < h.radius α A) (g : u ∈ V.good ρ (h.k*z)) :
    Nonempty (Band.Field h.P h.w u z ρ (2*min α (rateOf β))
      (gapConstant h.k B) (rowCost h.w α A (rateOf β) (matrixPrice B β))
      (h.P.effective h.w U.D G z u) (Neumann.centeredBox h.P.Scalar a)) := by
  have r := h.step.input
  have q := r.exponent h.P
  have j := r.assignment h.P U.D
  have f := r.rate.positive
  have e := Round.chordal g
  have g₀ := curvatureLimit_pos f h.w α A (rateOf β) (matrixPrice B β)
  have well := h.P.effective_well u h.w s p q t r.grids.child.east.toRepeats
    r.grids.child.north.toRepeats r.cover r.aspect j f e m.size
    (b.parent.trans (half_le_self g₀.le)) b.positive.ne' b.limit
  have i := r.grids.interior h.P u h.w s p q t (σ := 1) (by simp) r.cover r.aspect j
    v b m.margin g r.scale_bound r.rate l
  exact Band.present_field b.positive v f a well i.2.2 w.captured

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh
