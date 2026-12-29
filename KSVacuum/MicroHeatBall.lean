import KSVacuum.MicroHeatMotion

/-!
# Finite observation maximum inequality in the physical ball
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

def region (a : GroupQ) (R : ℝ) := {q | geodesic a q < R}

theorem region_measurable (a : GroupQ) (R : ℝ) : MeasurableSet (region a R) := by
  have d := continuous_first geodesic_continuous a
  exact measurableSet_lt d.measurable measurable_const

theorem region_mono (a : GroupQ) {r R : ℝ} (u : r ≤ R) : region a r ⊆ region a R :=
  fun _ h => lt_of_lt_of_le h u

theorem region_gap (a p : GroupQ) {R : ℝ} (hr : 0 ≤ R) (e : geodesic a p ≤ R/4) :
    (∀ q ∉ region a R, ∀ z ∈ region a (R/2), R/4 ≤ geodesic q z) ∧
    (∀ z ∉ region a (R/2), R/4 ≤ geodesic p z) := by
  constructor
  · intro q h z y
    have x := le_of_not_gt (show ¬ geodesic a q < R from h)
    change geodesic a z < R/2 at y
    have m := geodesic_triangle a z q
    rw [geodesic_comm z q] at m
    linarith only [x,y,m,hr]
  intro z y
  have x := le_of_not_gt (show ¬ geodesic a z < R/2 from y)
  linarith only [x,e,geodesic_triangle a p z]

variable {s R : ℝ} (hs : 0 < s) (hr : 0 ≤ R)
include hs hr

theorem region_survival (n : ℕ) (v : 36 * clock s n ≤ 1)
    (a p : GroupQ) (e : geodesic a p ≤ R/4) :
    1 - 2 * endpointCost (clock s n) (R/4) ≤ surviving (region a R) s n p := by
  obtain ⟨g,y⟩ := region_gap a p hr e
  exact motion_maximum hs v (by positivity : 0 ≤ R/4) (region_measurable a R)
    (region_measurable a (R/2)) (region_mono a (by linarith)) g n le_rfl p y

/-- No factor in the maximum estimate grows with the number of observations. -/
theorem discrete_maximum (n : ℕ) (v : 36 * clock s n ≤ 1) (p : GroupQ) :
    1 - surviving (region p R) s n p ≤
      432 * upperRatio * exp (-(1/128)*R^2 / clock s n) := by
  have h := region_survival hs hr n v p p (by rw [geodesic_self]; positivity)
  unfold endpointCost at h
  rw [show -(1/8)*(R/4)^2 = -(1/128)*R^2 by ring] at h
  linarith only [h]

end KSVacuum.Physical.PW.Micro
