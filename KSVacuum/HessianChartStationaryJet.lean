import KSVacuum.HessianChartTagBranch

/-!
# Smooth stationary branches controlled by force derivatives at each base point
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

structure BranchControl (R : ℝ) (F : E → (I → ℝ) → ℝ) (a : E) (K : ℕ → ℝ) : Prop where
  smooth : SmoothBranch R F a
  bound : ∀ j : ℕ, 0 < j → ‖iteratedFDeriv ℝ j (fun z => point R (F z)) a‖ ≤ K j
  graph_bound : ∀ j : ℕ, 0 < j → ‖iteratedFDeriv ℝ j (graph R F) a‖ ≤ K j

variable [CompleteSpace E]

theorem control_branch {K : ℕ → ℝ} (pos : 0 < R)
    (w : ∀ᶠ b in 𝓝 a, Well G α c M V R L₀ s (F b))
    (d : ∀ j : ℕ, ForceCost j (Function.uncurry F) (graph R F a) (K j)) :
    BranchControl R F a (fun j => stationaryCost j (sensitivity α c M V s) K) := by
  have q : ∀ j : ℕ, ContDiffAt ℝ j (Function.uncurry F) (a,point R (F a)) :=
    fun j => (d j).smooth.of_le (by simp)
  have e := smooth_branch pos w q
  exact ⟨e,fun _ v => (e.uniform w d v).1,fun _ v => (e.uniform w d v).2⟩

end KSVacuum.Hessian.Coordinates
