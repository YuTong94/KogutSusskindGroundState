import KSVacuum.MicroHeatObserved

/-!
# The one-link bridge estimate against the full product Haar density
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf TimeRing

theorem bridgeStep_pos {T : ℝ} (ht : 0 < T) (n : ℕ) : 0 < bridgeStep T n := by
  unfold bridgeStep
  positivity

theorem bridgeStep_le {T : ℝ} (ht : 0 < T) (n : ℕ) : bridgeStep T n ≤ T := by
  have e := clock_ge (bridgeStep_pos ht n) n
  linarith only [ht,e,bridge_clock T n]

theorem unrestricted {s : ℝ} (hs : 0 < s) (n : ℕ) :
    killed Set.univ s n = oneLink (clock s n) := by
  unfold killed
  rw [Measure.restrict_univ]
  induction n with
  | zero => rw [clock_zero,skeleton]
  | succ n ih =>
    rw [skeleton,ih,clock_step,free_chain hs (clock_pos hs n)]

theorem density_integral {s : ℝ} (hs : 0 < s) (u : s ≤ 1) (n : ℕ) (p q : GroupQ) :
    (∫ z : Paths GroupQ n, chainDensity s p q z ∂base probability n) =
      oneLink (clock s n) p q := by
  have a := observed hs u MeasurableSet.univ n p q
  rw [unrestricted hs] at a
  simpa only [stays,Set.pi_univ,Measure.restrict_univ] using a

variable {T R : ℝ} (ht : 0 < T) (v : 18*T ≤ 1)
include ht v

theorem bridge_free (n : ℕ) (p q : GroupQ) :
    (∫ z : Paths GroupQ (n+n+1), chainDensity (bridgeStep T n) p q z
      ∂base probability (n+n+1)) = oneLink T p q := by
  rw [density_integral (bridgeStep_pos ht n) ((bridgeStep_le ht n).trans (by linarith)),
    clock_double,bridge_clock]

theorem bridge_tail (hr : 0 ≤ R) (n : ℕ) (a p q : GroupQ)
    (e : geodesic a p ≤ R/64) (f : geodesic a q ≤ R/64) :
    (∫ z in (stays (region a R) (n+n+1))ᶜ, chainDensity (bridgeStep T n) p q z
      ∂base probability (n+n+1)) ≤ bridgeCost T R *
        ∫ z, chainDensity (bridgeStep T n) p q z ∂base probability (n+n+1) := by
  have h := region_measurable a R
  have w := bridgeStep_pos ht n
  have u := (bridgeStep_le ht n).trans (by linarith only [v] : T ≤ 1)
  have d := integral_add_compl (stays_measurable h (n+n+1))
    (int_compact (μ := base probability (n+n+1)) (density_continuous w p q _))
  rw [observed w u h,bridge_free ht v n] at d
  rw [bridge_free ht v n]
  have b := discrete_bridge ht v hr n a p q e f
  unfold bridgeKernel at b
  linarith only [d,b]

end KSVacuum.Physical.PW.Micro
