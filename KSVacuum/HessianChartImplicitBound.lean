import KSVacuum.HessianChartLinearControl

/-!
# Dimension-independent all-order bounds for stationary points from a force estimate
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

def branchCost (S C : ℝ) := Jet.graphCost C (jointCost S C)
def graph (R : ℝ) (F : E → (I → ℝ) → ℝ) (z : E) := (z,point R (F z))

theorem SmoothBranch.graph_bound (h : SmoothBranch R F a)
    (w : ∀ᶠ b in 𝓝 a, Well G α c M V R L₀ s (F b))
    (p : 0 < r) (d : ContDiffAt ℝ r (jointForce F) (graph R F a))
    (u : ∀ j : ℕ, 0 < j → j ≤ r → ‖iteratedFDeriv ℝ j (jointForce F) (graph R F a)‖ ≤ C) :
    ‖iteratedFDeriv ℝ r (graph R F) a‖ ≤ branchCost (sensitivity α c M V s) C r := by
  have z := w.self_of_nhds
  have b := u 1 zero_lt_one p
  rw [norm_iteratedFDeriv_one] at b
  have c₀ := (norm_nonneg _).trans b
  have l : 0 ≤ jointCost (sensitivity α c M V s) C :=
    add_nonneg zero_le_one (mul_nonneg z.sensitivity_nonneg (add_nonneg zero_le_one c₀))
  have hf : ContDiffAt ℝ r (graph R F) a := contDiffAt_id.prodMk (h.1 r)
  have e : jointForce F ∘ graph R F =ᶠ[𝓝 a] fun _ => (0 : I → ℝ) :=
    w.mono (fun _ v => v.stationary)
  exact Jet.graph_bound c₀ l hf d u e (fun _ => rfl)
    (z.graph_lower (d.differentiableAt (by exact_mod_cast p.ne')) b) _ p le_rfl

theorem SmoothBranch.bound (h : SmoothBranch R F a)
    (w : ∀ᶠ b in 𝓝 a, Well G α c M V R L₀ s (F b))
    (p : 0 < r) (d : ContDiffAt ℝ r (jointForce F) (graph R F a))
    (u : ∀ j : ℕ, 0 < j → j ≤ r → ‖iteratedFDeriv ℝ j (jointForce F) (graph R F a)‖ ≤ C) :
    ‖iteratedFDeriv ℝ r (fun z => point R (F z)) a‖ ≤ branchCost (sensitivity α c M V s) C r := by
  have t := h.graph_bound w p d u
  have hf : ContDiffAt ℝ r (graph R F) a := contDiffAt_id.prodMk (h.1 r)
  apply le_trans _ t
  change ‖iteratedFDeriv ℝ r ((ContinuousLinearMap.snd ℝ E (I → ℝ)) ∘ graph R F) a‖ ≤ _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hf le_rfl]
  exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
    (fun m => (norm_snd_le _).trans ((iteratedFDeriv ℝ r (graph R F) a).le_opNorm m))

end KSVacuum.Hessian.Coordinates
