import KSVacuum.HessianChartTagBound

/-!
# Force estimates depend only on the local germ in the joint variables
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x : I → ℝ}
variable {r : ℕ} (G : Grid I) (j : Fin r → I)
open Real
variable {α β B C V : ℝ} {s : ℕ} {K L : (Fin r → I) → ℝ}
variable {y : I → ℝ} {h : (I → ℝ) → ℝ}
open Metric
variable {G : Grid I} {c M R L₀ : ℝ}
open Matrix
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → (I → ℝ) → ℝ} {a : E}
variable {U W : E × (I → ℝ) → ℝ} {z : E × (I → ℝ)} (i : I)
  (u : ContDiffAt ℝ (↑(r+1 : ℕ)) U z) (v : ContDiffAt ℝ (↑(r+1 : ℕ)) W z)

theorem ForceCost.congr (t : ForceCost r U z C) (e : W =ᶠ[𝓝 z] U) : ForceCost r W z C := by
  refine ⟨t.smooth.congr_of_eventuallyEq e,t.nonneg,fun i => ?_⟩
  have p : tagged W i =ᶠ[𝓝 z] tagged U i := by
    filter_upwards [show fderiv ℝ W =ᶠ[𝓝 z] fderiv ℝ U from e.fderiv] with y hy
    rw [tagged,tagged,hy]
  rw [(p.iteratedFDeriv ℝ r).eq_of_nhds]
  exact t.estimate i

end KSVacuum.Hessian.Coordinates
