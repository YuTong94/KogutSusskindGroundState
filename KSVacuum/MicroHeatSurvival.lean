import KSVacuum.MicroHeatOscillation
import KSVacuum.RegularUpperWalk

/-!
# Uniform conditional survival of the actual spatial lattice bridge
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf

variable {N M : ℕ} [NeZero N] [NeZero M]

def killedWalk (a s R : ℝ) (n : ℕ) (A P Q : SpatialEdge N M → GroupQ) :=
  ∫ Z in allInside A R (n+n+1),
    walkDensity (bridgeStep (a*s) n) P Q (weight a s spatialPotential P Q) Z
      ∂walkLaw (SpatialEdge N M) (n+n+1)

variable {a c s R : ℝ} (ha : 0 < a) (hs : 0 < s) (small : 36 * (a*s) ≤ 1)
include ha hs small

theorem killedWalk_upper (n : ℕ) (A P Q : SpatialEdge N M → GroupQ) :
    killedWalk a s R n A P Q ≤ walkKernel a s spatialPotential n P Q := by
  have w := bridgeStep_pos (mul_pos ha hs) n
  have u := (bridgeStep_le (mul_pos ha hs) n).trans (by linarith only [small] : a*s ≤ 1)
  exact setIntegral_le_integral (s := allInside A R (n+n+1))
    (int_compact (walkDensity_continuous w
      (weight_continuous a s spatialPotential_continuous P Q _) P Q))
    (ae_of_all _ fun Z => mul_nonneg (weight_pos _ _ _ _ _ _).le
      (prod_nonneg fun i _ => density_nonneg w u (P i) (Q i) (Z i)))

/-- All even subdivisions and all link counts share the same per-link exit rate.
The center need not coincide with either endpoint. -/
theorem walk_survival (w : s ≤ c) (r : 64*c ≤ R) (cost : exitCost a c R ≤ 1)
    (n : ℕ) (A P Q : SpatialEdge N M → GroupQ)
    (e : ∀ i, geodesic (A i) (P i) ≤ R/64) (f : ∀ i, geodesic (A i) (Q i) ≤ R/64) :
    (1 - exitCost a c R) ^ Fintype.card (SpatialEdge N M) *
      walkKernel a s spatialPotential n P Q ≤ killedWalk a s R n A P Q := by
  have d := (exit_absorb ha hs (by linarith only [w,r] : 64*s ≤ R)).trans
    (exit_monotone ha hs w R)
  have z := bridge_product (mul_pos ha hs) (by linarith only [small]) (by linarith : 0 ≤ R)
    n A P Q e f (weight_continuous a s spatialPotential_continuous P Q _)
    (fun Z => (weight_pos a s spatialPotential P Q Z).le) (exp_pos (16*s/a)).le
    (weight_oscillation ha hs _ P Q) (d.trans cost)
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr cost) (sub_le_sub_left d 1) _)
    (walkKernel_nonneg ha hs small n P Q spatialPotential)).trans z

end KSVacuum.Physical.PW.Micro
