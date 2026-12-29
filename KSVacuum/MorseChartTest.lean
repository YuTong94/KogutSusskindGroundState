import KSVacuum.MorseChartRates

/-!
# Constructing the uniform chart estimates directly from eleven spatial derivatives
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

variable {I : Type} [Fintype I] {x : I → ℝ} {s n : ℕ}
  {G : Grid I} {F : (I → ℝ) → I → ℝ} {f : (I → ℝ) → ℝ}
  {α β B L R V c M : ℝ}

def morseRate (α c M β : ℝ) := directRate α c (2*M) (β/2) 9
def morseCost (V α c M β B R : ℝ) (s : ℕ) :=
  mapCost V α c (2*M) (β/2) (2*B) (R/2) s 9
def morseSlope (V α c M : ℝ) (s : ℕ) := 2*rootCost V α c (2*M) s

attribute [local irreducible] directRate mapCost rootCost

namespace Well
variable [DecidableEq I] (t : Well G α c M V R L s f) (hr : 0 < R)
  (hc : R ≤ cubeSize V α c M L s) (p : 0 < β)
  (h : ∀ x ∈ closedBall 0 R, Spatial G β 11 B x f)
include t hr hc p h

theorem chart_test :
    ChartTest G (morseRate α c M β) (morseCost V α c M β B R s)
      (morseSlope V α c M s) (R/2) V s 8 (chart (averaged R f)) := by
  have q := t.averaged_family
  have a : 0 ≤ 2*B := mul_nonneg (by norm_num) (h 0 (mem_closedBall_self hr.le)).pos
  have l := half_pos p
  have v : ∀ z ∈ ball 0 (R/2), MatrixTest G (β/2) 9 (2*B) z (averaged R f) :=
    fun _ hz => averaged_local t.half hz h
  refine ⟨direct_rate q l 9,map_cost q l a 9,
    mul_nonneg (by norm_num) (q.center.rootCost_nonneg q.volume s),
    q.radius,q.geometry,q.volume,(q.inverse (contractions hr.le hc).2).2.2,?_⟩
  exact fun _ hx => forward_test q v l a hx

end Well

end KSVacuum.Hessian.Coordinates
