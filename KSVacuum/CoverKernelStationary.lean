import KSVacuum.CoverKernelTiledAction
import KSVacuum.HessianContraction

/-!
# Stationarity and uniqueness under finite repetitions of the field
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
variable {I A Ω : Type} {r : ℕ}

open Coordinates
variable [Fintype I] [Fintype A] [Fintype Ω]
variable {F : Ω → (A → ℝ) → ℝ} {p : Ω → A → Lift I} {v : I → ℝ}

variable [NeZero r]

open Metric

def duplicate (I : Type) (r : ℕ) : (I → ℝ) →L[ℝ] (Copies I r → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.1

theorem duplicate_closed {R : ℝ} (x : v ∈ closedBall 0 R) :
    duplicate I r v ∈ closedBall 0 R := by
  rw [mem_closedBall_zero_iff] at x ⊢
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans x)).mpr fun i =>
    (norm_le_pi_norm v i.1).trans x

theorem one_eq {X : Type} {u v : Fin 1 → X} : u = v ↔ u 0 = v 0 := by
  exact ⟨fun e => congrFun e _,fun e => funext fun i => by rw [Subsingleton.elim i 0,e]⟩

omit [Fintype I] in
theorem placed_one (b : Fin 1 → Lift I) (g : ℝ) (i : Copies I r) :
    (∑ z : Grid.Sites r r r, if (fun a => placed (b a) z) = (fun _ => i) then g else 0) =
      if (fun a => (b a).1) = (fun _ => i.1) then g else 0 := by
  by_cases e : (b 0).1 = i.1 <;> simp [one_eq,placed_eq,e]

theorem repeated_force (h : ∀ u, ContDiffAt ℝ 1 (F u) (sample (p u) v)) :
    force (repeated r p F) (duplicate I r v) = duplicate I r (force (action p F) v) := by
  funext i
  have t := tiled_terms h (fun _ : Fin 1 => i)
  have w := action_entry (fun _ : Fin 1 => i.1) h
  rw [entry,iteratedFDeriv_one_apply] at t
  rw [entry,iteratedFDeriv_one_apply] at w
  refine t.trans (Eq.trans ?_ w.symm)
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ =>
    placed_one (fun a => p u (b a)) (entry (F u) (sample (p u) v) b) i

theorem stationary_repeat {R : ℝ} (h : ∀ u, ContDiffAt ℝ 1 (F u) (sample (p u) v))
    (s : force (action p F) v = 0) (x : v ∈ closedBall 0 R)
    (j : Set.InjOn (force (repeated r p F)) (closedBall 0 R))
    {y : Copies I r → ℝ} (w : y ∈ closedBall 0 R) (z : force (repeated r p F) y = 0) :
    y = duplicate I r v := by
  apply j w (duplicate_closed x)
  rw [repeated_force h,s,map_zero,z]

end Sheets

end KSVacuum.Hessian.Cover
