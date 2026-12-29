import KSVacuum.CoverKernelSemigroupConsistency
import KSVacuum.CoverKernelSemigroupDensity
import KSVacuum.CoverKernelSemigroupSquare
import KSVacuum.CoverKernelSemigroupLevel

/-!
# The continuous magnetic walk limit is a representative of the physical heat kernel
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

open Function (uncurry)
variable {N m : ℕ} [NeZero N] (hN : 2 ≤ N) (hm : 1 < m) {x s : ℝ} (hx : 0 < x)
  (hs : 0 < s) (small : 36*(x/N*s) ≤ 1)

theorem physical_mode (k : ℕ) :
    let p := fullProblem hN hm hx (le_refl 0)
    operator (squareHeat_continuous (show 0 < x/N from by positivity) hs small)
      (p.vector k).val = exp (-(s/N)*p.level k) • (p.vector k).val := by
  intro p
  have ha : 0 < x/N := by positivity
  have d : 0 ≤ p.level k/N := div_nonneg (p.nonneg k) (by positivity)
  have t := evolve_limit p.pos ha hs (squareField N) squareField_nonneg d
    (full_level hN hm hx k)
  rw [show -(s/N)*p.level k = -s*(p.level k/N) from by ring]
  exact tendsto_nhds_unique (square_action ha hs small (p.vector k).val) t

include small in
/-- Equality of the measured kernel and the continuous subdivision limit.
This identifies the same time scale and potential as the Hamiltonian
with bare coupling, without a bridge or Trotter hypothesis. -/
theorem physical_kernel :
    uncurry ((fullProblem hN hm hx (le_refl 0)).density
      (show 0 < s/N from by positivity)) =ᵐ[(law N).prod (law N)]
        uncurry (squareHeat (x/N) s) :=
  density_agrees (fullProblem hN hm hx (le_refl 0)) rfl (show 0 < s/N from by positivity)
    (squareHeat_continuous (by positivity) hs small) (physical_mode hN hm hx hs small)

end KSVacuum.Physical.PW.Micro.Evolution
