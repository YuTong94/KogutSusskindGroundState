import KSVacuum.RectNeumannReadout
import KSVacuum.RectNeumannField
import KSVacuum.RectNeumannPrice
import KSVacuum.CoarseFrameBandCompare
import KSVacuum.RegularUpperGibbsComparison

/-!
# The physical two-band chart on an unequal grid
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
  cubeRadius freeRadius zLimit variationBound rowCost extractionDepth marginDepth

namespace GridMove
variable (s : Series.Admissible G α A) (p : 0 < α) (t : ClassicalSymmetry G)
  (l : RatioOK h.k (ratePrice B β)) (v : 0 < ρ)
  (m : h.Room α A z)
  (b : Ready h.w α A (rateOf β) (matrixPrice B β) B 1 z)
  (b' : Ready h.w α A (rateOf β) (matrixPrice B β) B ρ z)
  (budget : Band.BudgetAt h.w α A B β a d ρ z)
  (target : h.HistoryStep α A 1 z G F S W) (source : h.HistoryStep α A ρ z G F S W')
  (j : Band.Room h.k U.T V.T r R pad) (depth : 2*(a*log (1/z)) ≤ (pad:ℝ))
  (hx : x ∈ V.good ρ (h.k*z)) (hy : y ∈ V.good ρ (h.k*z)) (hu : u ∈ V.good 1 (h.k*z))
  (e₁ : u ∘ Band.read V.N V.M V.T R false = x ∘ Band.read V.N V.M V.T R false)
  (e₂ : u ∘ Band.read V.N V.M V.T R true = y ∘ Band.read V.N V.M V.T R true)

include s p t l v m b b' budget target source j depth hx hy hu e₁ e₂

theorem band_data :
    Nonempty (h.BandData α A ρ z G r x y u
      (Band.price h.w α A B β * V.sites * (z^4 + Scales.tail d z))) := by
  have hz := b.positive
  have e : 0 < h.radius α A :=
    (mul_pos (angleCost_pos _) (threshold_pos zero_lt_one hz)).trans_le target.captured
  obtain ⟨f⟩ := local_field s p t l zero_lt_one m b target e hu
  obtain ⟨q⟩ := local_field s p t l v m b' source e hx
  obtain ⟨w⟩ := local_field s p t l v m b' source e hy
  let D := Neumann.centeredBox h.P.Scalar e
  have box : D.carrier = h.fullCube α A := Neumann.centered_carrier e
  have inside : D.carrier ⊆ closedBall 0 h.w.core := by
    rw [box]
    exact closedBall_subset_closedBall ((cube_below_free h.w α A (rateOf β)
      (matrixPrice B β) h.step.input.rate.positive).le.trans (below_core ..))
  have f₀ := h.step.input
  have v₀ := f₀.exponent h.P
  have s₀ := f₀.assignment h.P U.D
  have dec := h.P.effective_decay s p s₀ v₀ (jetBound h.w 1)
    (small_bills f₀.rate.positive b.limit).1 hz.ne'
  have cmp := Band.compares h.P h.w j (target.domain hu) (source.domain hx)
    (source.domain hy) e₁ e₂ inside f.model q.model w.model dec (lt_min p v₀) hz
    (mul_nonneg zero_le_two e.le) (fun i => by
      change h.radius α A - -(h.radius α A) ≤ 2*h.radius α A
      linarith) depth f.regular q.regular w.regular
  refine ⟨⟨D,f.Q,q.Q,w.Q,f.x,2*min α (rateOf β),gapConstant h.k B,
    rowCost h.w α A (rateOf β) (matrixPrice B β),
    2*actionBound h.w 1 α A (rateOf β) (matrixPrice B β),2*h.radius α A,
    multiplicity h.k * 8,3,tubeWidth h.w 1,a,box,f.model.energy,q.model.energy,
    w.model.energy,cmp,budget.cutoff,tubeWidth_pos zero_lt_one _,?_,f.stationary,
    q.strict v hz budget.tight _,w.strict v hz budget.tight _,
    f.margin zero_lt_one hz,f.hit zero_lt_one hz⟩⟩
  rw [budget.exponent]
  exact h.band_charge (Band.expense h.w α A B β) _ z

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh
