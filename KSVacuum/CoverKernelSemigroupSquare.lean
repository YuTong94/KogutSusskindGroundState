import KSVacuum.CoverKernelSemigroupScale
import KSVacuum.CoverKernelSemigroupUniform
import KSVacuum.MicroHeatSpatialLimit

/-!
# Pulling the spatial limit back to configurations in finite coordinates
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

open Function (uncurry)
variable {N : ℕ} [NeZero N] {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (small : 36*(a*s) ≤ 1)

def squareHeat (a s : ℝ) (U V : Config N) :=
  kernelLimit a s spatialPotential (squareSpatial U) (squareSpatial V)

include ha hs small

theorem squareHeat_continuous : Continuous (uncurry (squareHeat (N := N) a s)) :=
  (spatial_continuous (N := N) (M := N) ha hs small).comp
    ((squareContinuous.comp continuous_fst).prodMk (squareContinuous.comp continuous_snd))

theorem square_uniform :
    TendstoUniformly (fun n => uncurry (dyadicKernel a (squareField N) n s))
      (uncurry (squareHeat a s)) atTop := by
  have e (n : ℕ) : uncurry (dyadicKernel a (squareField N) n s) =
      uncurry (dyadicKernel a spatialPotential n s) ∘ Prod.map squareSpatial squareSpatial := by
    funext z
    exact square_dyadic a s n z.1 z.2
  simp_rw [e]
  exact (spatial_limit ha hs small).comp (Prod.map squareSpatial squareSpatial)

theorem square_action (v : Hilbert N) :
    Tendsto (fun n => operator (dyadic_continuous ha hs (squareField N).continuous n) v)
      atTop (𝓝 (operator (squareHeat_continuous ha hs small) v)) :=
  operator_limit (squareHeat_continuous ha hs small) v
    (dyadic_continuous ha hs (squareField N).continuous) (square_uniform ha hs small)

end KSVacuum.Physical.PW.Micro.Evolution
