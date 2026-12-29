import KSVacuum.MorseRadial
import KSVacuum.MorseRegions
import KSVacuum.HessianChartPoint
import KSVacuum.UniformCube

/-!
# Applying the nested construction at the uniquely selected stationary point
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {α c M a b L V B R : ℝ} {k : ℕ}
  {G : Grid I} {Q : (I → ℝ) → Mat I} {E A W f : (I → ℝ) → ℝ} {r : ℕ∞}
variable {x u : I → ℝ}
open Coordinates
namespace Coordinates

def averaged (R : ℝ) (f : (I → ℝ) → ℝ) :=
  radial (fun x => matrix f (point R f + x))

def shifted (R : ℝ) (f A : (I → ℝ) → ℝ) := fun x => A (point R f + x)

omit [DecidableEq I] in
theorem matrix_smooth (hf : ContDiffAt ℝ ∞ f x) (i j : I) :
    ContDiffAt ℝ ∞ (fun z => matrix f z i j) x := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  exact (h.clm_apply (contDiffAt_const (c := axis j))).clm_apply (contDiffAt_const (c := axis i))

namespace Well
variable (t : Well G α c M V R L k f)
include t

omit [DecidableEq I] in
theorem averaged_family : Family G α c (2*M) V k (R/2) (2*L) (averaged R f) :=
  (t.family.recenter t.half).average

theorem morse_identity (x : I → ℝ) (hx : x ∈ closedBall 0 (R/2)) :
    shifted R f f x = shifted R f f 0 + (∑ i, (chart (averaged R f) x i)^2)/2 := by
  simp only [shifted,add_zero]
  exact t.basin.2.2.2.2.2.1 x hx

theorem forward_smooth (hf : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ f z)
    (x : I → ℝ) (hx : x ∈ ball 0 (R/2)) :
    ContDiffAt ℝ ∞ (chart (averaged R f)) x :=
  t.family.coordinates_smooth (r := ⊤) (fun z hz => matrix_smooth (hf z hz)) t.half hx

omit [DecidableEq I] in
theorem shifted_smooth (ha : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ A z)
    (x : I → ℝ) (hx : x ∈ ball 0 (R/2)) :
    ContDiffAt ℝ ∞ (shifted R f A) x :=
  (ha _ (in_cube t.half (ball_subset_closedBall hx))).comp
    (f := fun x => point R f+x) x (by fun_prop)

end Well
end Coordinates

end KSVacuum.Hessian
