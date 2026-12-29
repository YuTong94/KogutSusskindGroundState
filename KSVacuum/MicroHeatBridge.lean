import KSVacuum.MicroHeatMidpoint
import KSVacuum.MicroHeatBridgeScale

/-!
# A uniform two-sided endpoint bridge comparison on every even mesh
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

def bridgeStep (T : ℝ) (n : ℕ) := T / (2*((n:ℝ)+1))

theorem bridge_clock (T : ℝ) (n : ℕ) : 2 * clock (bridgeStep T n) n = T := by
  rw [clock,bridgeStep]
  field_simp

def bridgeKernel (D : Set GroupQ) (T : ℝ) (n : ℕ) :=
  killed D (bridgeStep T n) (n+n+1)

variable {T R : ℝ} (ht : 0 < T) (u : 18*T ≤ 1) (hr : 0 ≤ R)
include ht u

theorem bridge_le (D : Set GroupQ) (n : ℕ) (p q : GroupQ) :
    bridgeKernel D T n p q ≤ oneLink T p q := by
  have h : 0 < bridgeStep T n := by unfold bridgeStep; positivity
  have e : clock (bridgeStep T n) (n+n+1) = T := (clock_double _ _).trans (bridge_clock _ _)
  exact (killed_upper h D (n+n+1) (by linarith only [e,u]) p q).trans_eq
    (congrArg (fun t => oneLink t p q) e)

include hr

/-- The survival estimate applies in particular to all dyadic subdivisions.
Only the two fixed endpoint distances enter. -/
theorem discrete_bridge (n : ℕ) (a p q : GroupQ)
    (e : geodesic a p ≤ R/64) (f : geodesic a q ≤ R/64) :
    (1 - bridgeCost T R) * oneLink T p q ≤ bridgeKernel (region a R) T n p q := by
  have h : 0 < bridgeStep T n := by unfold bridgeStep; positivity
  have b := bridge_clock T n
  have d : geodesic p q ≤ R/32 := by
    linarith only [geodesic_triangle p a q,geodesic_comm a p,e,f]
  have i := midpoint_ball h hr n (by linarith only [u,b]) a p q
    (by linarith only [hr,e]) (by linarith only [hr,f])
  have j := bridge_scale (clock_pos h n) (by linarith only [b,u]) p q d
  rw [b] at i j
  unfold bridgeKernel
  linarith only [i,j]

theorem discrete_bridge_exit (n : ℕ) (a p q : GroupQ)
    (e : geodesic a p ≤ R/64) (f : geodesic a q ≤ R/64) :
    1 - bridgeKernel (region a R) T n p q / oneLink T p q ≤ bridgeCost T R := by
  have d := oneLink_pos ht (by linarith only [u]) p q
  exact sub_le_comm.mp ((le_div_iff₀ d).mpr (discrete_bridge ht u hr n a p q e f))

end KSVacuum.Physical.PW.Micro
