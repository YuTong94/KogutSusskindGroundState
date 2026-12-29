import KSVacuum.LocalJetChartLog
import KSVacuum.MorseInputs

/-!
# A uniform pair of derivative bounds on the inner image
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

variable {I : Type} [Fintype I] {x : I → ℝ} {s n : ℕ}
  {G : Grid I} {F : (I → ℝ) → I → ℝ} {f : (I → ℝ) → ℝ}
  {α β B L R V c M : ℝ}

def commonRate (V α B L β : ℝ) (s : ℕ) :=
  min β (min (backRate (jacInvRate V α B L s 8) 8) (chartLogRate V α B L s 7))

def inversePrice (V α B L R : ℝ) (s : ℕ) :=
  backCost V (jacInvRate V α B L s 8) (jacCost V α B L s 8) R s 8

attribute [local irreducible] backRate jacInvRate chartLogRate jacCost

namespace ChartTest
variable [DecidableEq I] (h : ChartTest G α B L R V s 8 F)
include h

omit [DecidableEq I] in
theorem common_positive (e : 0 < β) : 0 < commonRate V α B L β s := by
  rw [commonRate]
  refine lt_min e (lt_min ?_ ?_)
  · exact (back_rate h.inverse_rate.1 8).1
  exact h.log_positive

omit [DecidableEq I] in
theorem inverse_nonneg : 0 ≤ inversePrice V α B L R s :=
  h.radius.trans (back_cost ..)

theorem inverse_on_image (β : ℝ) (a : x ∈ ball 0 R) :
    VectorTest G (commonRate V α B L β s) 8 (inversePrice V α B L R s) (F x)
      (back F (closedBall 0 R)) :=
  (h.inverse_map a (r := 8) (by decide)).weaken
    ((min_le_right ..).trans (min_le_left ..)) le_rfl

theorem determinant_in_ball (β : ℝ) (a : x ∈ ball 0 R) :
    Spatial G (commonRate V α B L β s) 8 (chartLogCost V α B L s 7) x
      (fun z => log |(fderiv ℝ F z).det|) := by
  have t := h.log_spatial a
  have d : logD (jacD F) = fun z => log |(fderiv ℝ F z).det| := by
    ext
    rw [logD,jacD_det]
  rw [d] at t
  exact t.weaken ((min_le_right ..).trans (min_le_right ..)) le_rfl le_rfl

end ChartTest

end KSVacuum.Hessian.Coordinates
