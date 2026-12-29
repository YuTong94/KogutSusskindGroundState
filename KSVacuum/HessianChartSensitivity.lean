import KSVacuum.HessianChartImplicit

/-!
# Implicit derivatives of every finite order and the exact first variation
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
variable [DecidableEq I] [CompleteSpace E]

def SmoothBranch (R : ℝ) (F : E → (I → ℝ) → ℝ) (a : E) : Prop :=
  (∀ j : ℕ, ContDiffAt ℝ j (fun b => point R (F b)) a) ∧
  HasStrictFDerivAt (fun b => point R (F b))
    (-(linear (matrix (F a) (point R (F a)))⁻¹) ∘L
      fderiv ℝ (fun b => force (F b) (point R (F a))) a) a

theorem smooth_branch (pos : 0 < R)
    (w : ∀ᶠ b in 𝓝 a, Well G α c M V R L₀ s (F b))
    (q : ∀ j : ℕ, ContDiffAt ℝ j (Function.uncurry F) (a,point R (F a))) :
    SmoothBranch R F a := by
  have m (j : ℕ) := implicit_point pos (Nat.succ_ne_zero j) w
    (joint_force_smooth (r := j+1) (by simpa using q (j+1+1)))
  exact ⟨fun j => (m j).1.of_le (by simp),(m 0).2⟩

omit [CompleteSpace E] in
theorem SmoothBranch.response (h : SmoothBranch R F a) (b : E) :
    fderiv ℝ (fun z => point R (F z)) a b =
      -((matrix (F a) (point R (F a)))⁻¹ *ᵥ
        (fderiv ℝ (fun z => force (F z) (point R (F a))) a b)) := by
  rw [h.2.hasFDerivAt.fderiv]
  rfl

end KSVacuum.Hessian.Coordinates
