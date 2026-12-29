import KSVacuum.VarianceSymmetryHistoryStep

/-!
# Uniform small-spacing hypotheses imply the concrete history transition
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

variable {k : ℕ} (w : Window k)
attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian
attribute [local irreducible] cubeRadius freeRadius chargeWidth


theorem history_capture (k : ℕ) (R ρ : ℝ) :
    Weak.small fun z => 0 < R → angleCost k * threshold ρ z ≤ R := by
  by_cases b : 0 < R
  · apply (child_small (angleCost k * ρ) b).mono
    intro z _ _ x _
    simpa only [threshold,mul_assoc] using x
  exact ⟨1/2,by norm_num,by norm_num,fun _ _ _ v => (b v).elim⟩

theorem history_inside (bB : 0 < B) (α A γ J : ℝ) :
    cubeRadius w α A γ J B < w.free := by
  have a := free_pos bB w α A γ J
  have d := (below_core w α A γ J B).trans_lt w.core_lt
  rw [cubeRadius,Hessian.Coordinates.sampleRadius]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right Hessian.integration_le (by norm_num)) ?_
  linarith

theorem history_ready (p : 0 < α) (bB : 0 < B) (hρ : 0 < ρ)
    (ratio₀ : RatioOK k (ratePrice B β)) (A : ℝ) :
    Weak.small fun z => HistoryReady w α A B β ρ z := by
  have a := child_small ρ (show 0 < (2:ℝ)*π by positivity)
  have d := history_capture k (cubeRadius w α A (rateOf β) (matrixPrice B β) B) ρ
  apply ((uniform_parity w p bB hρ ratio₀ A).and ((layer_spacing w hρ).and (a.and d))).mono
  rintro z hz _ ⟨u,⟨v,x⟩,l,y⟩ X Y _ _ c U V P step o h₀ size G s t s₁ g₀ g₁
  have h := step.input
  have q := h.exponent P
  have j := h.assignment P U.D
  have sz : FitsWindow V.N V.M V.T
      (depthAt w α A (rateOf β) (matrixPrice B β) B) := by
    unfold GridMove.Room at size
    exact (size.mono (le_max_left ..)).mono (le_max_left ..)
  have a₀ := h.grids.child.east.toRepeats
  have a₁ := h.grids.child.north.toRepeats
  have f := P.sample_positive 1 w s p q t a₀ a₁ h.cover h.aspect j bB (trivial V.N V.M V.T)
    sz (curvatureLimit_pos bB w α A (rateOf β) (matrixPrice B β)).le hρ
  have e := u P step o size G s t s₁ g₀ g₁ U.D
  exact ⟨⟨(threshold_pos hρ hz).le,l⟩,x,v,y f.1,history_inside w bB α A _ _,
    activity_measurable j q G z,activity_invariant j q s p t s₁ z,
    fun W hW => e.2.2.2 W hW V.D⟩

end KSVacuum.Haar.Forest.Rect.Mesh
