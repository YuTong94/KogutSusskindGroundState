import KSVacuum.HessianChartTagCongr

/-!
# All-order bounds for the stationary map from derivatives with a fixed free label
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

def capCost (r : ℕ) (K : ℕ → ℝ) := ∑ j ∈ range (r+1), |K j|

def stationaryCost (r : ℕ) (S : ℝ) (K : ℕ → ℝ) := branchCost S (capCost r K) r

theorem stationaryCost_large (r : ℕ) (S : ℝ) (K : ℕ → ℝ) :
    1 ≤ stationaryCost r S K := Jet.graphCost_large _ _ _

theorem SmoothBranch.uniform (h : SmoothBranch R F a)
    (w : ∀ᶠ b in 𝓝 a, Well G α c M V R L₀ s (F b))
    {K : ℕ → ℝ}
    (d : ∀ j : ℕ, ForceCost j (Function.uncurry F) (graph R F a) (K j)) (p : 0 < r) :
    ‖iteratedFDeriv ℝ r (fun z => point R (F z)) a‖ ≤
      stationaryCost r (sensitivity α c M V s) K ∧
    ‖iteratedFDeriv ℝ r (graph R F) a‖ ≤ stationaryCost r (sensitivity α c M V s) K := by
  have e := (d r).smooth
  push_cast at e
  have m : ContDiffAt ℝ r (jointForce F) (graph R F a) := joint_force_smooth e
  have t (j : ℕ) (_ : 0 < j) (hj : j ≤ r) :
      ‖iteratedFDeriv ℝ j (jointForce F) (graph R F a)‖ ≤ capCost r K :=
    (d j).joint.trans ((le_abs_self _).trans
      (single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))))
  exact ⟨h.bound w p m t,h.graph_bound w p m t⟩

end KSVacuum.Hessian.Coordinates
