import KSVacuum.MorseChartTest

/-!
# Discharging the spatial bounds for both terms of the transformed action
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Radial
variable {I : Type} [Fintype I] [DecidableEq I] {α c M a b L V B R β : ℝ} {s : ℕ}
  {G : Grid (I × Fin 3)} {f : Space I → ℝ}

def transformRate (V α c M β B R : ℝ) (s : ℕ) :=
  commonRate V (morseRate α c M β) (morseCost V α c M β B R s) (morseSlope V α c M s) β s

def transformPrice (V α c M β B R : ℝ) (s : ℕ) :=
  inversePrice V (morseRate α c M β) (morseCost V α c M β B R s) (morseSlope V α c M s) (R/2) s

def determinantPrice (V α c M β B R : ℝ) (s : ℕ) :=
  chartLogCost V (morseRate α c M β) (morseCost V α c M β B R s) (morseSlope V α c M s) s 7

theorem transform_le (V α c M β B R : ℝ) (s : ℕ) : transformRate V α c M β B R s ≤ β :=
  min_le_left ..

attribute [local irreducible] morseRate morseCost morseSlope inversePrice chartLogCost commonRate

namespace Well
variable (t : Well G α c M V R L s f) (hr : 0 < R) (hc : R ≤ cubeSize V α c M L s)
  (p : 0 < β) (h : ∀ x ∈ closedBall 0 R, Spatial G β 11 B x f)
include t hr hc p h

theorem chart_bounds :
    ChartBounds G (transformRate V α c M β B R s) (transformPrice V α c M β B R s)
      (determinantPrice V α c M β B R s) R (clipRadius V α c M R s) f := by
  have q := t.chart_test hr hc p h
  refine ⟨q.common_positive p,q.inverse_nonneg,q.log_nonneg,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := t.averaged_family.inner_preimage (contractions hr.le hc).2 (half_pos hr) hy
    exact q.inverse_on_image β hx
  exact fun _ hx => q.determinant_in_ball β hx

end Well

end KSVacuum.Hessian.Coordinates
