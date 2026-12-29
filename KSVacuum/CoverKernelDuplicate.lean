import KSVacuum.CoverKernelIntertwine
import KSVacuum.CoverKernelStationary
import KSVacuum.CoverKernelPrice

/-!
# Repeated action Hessians act on repeated fields by the small-period Hessian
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

open Matrix
variable [DecidableEq I]

theorem intertwines_box {G : Grid (Lift I)} {K : Lift I → Lift I → ℝ} {α C : ℝ}
    (a : Rows G α C K) (h : (quotient I).Compatible K) (r : ℕ) [NeZero r] :
    Intertwines Prod.fst ((quotient I).matrix K) ((box I r).matrix K) := by
  intro x
  funext i
  rw [(box I r).read_periodic a,Function.comp_apply]
  have t := (quotient I).action a ((box I r).lift i) x
  simp only [h ((box I r).lift i)] at t
  exact t.symm

omit [DecidableEq I] in
theorem finite_price (p : Ω → A → Lift I) (F : Ω → (A → ℝ) → ℝ) (v : I → ℝ) :
    ∃ C, Rows (grid (fun _ : I => (0 : Grid.Sites 1 1 1))) 0 C (hessian p F v) := by
  let d := fun _ : I => (0 : Grid.Sites 1 1 1)
  have b (i : I) : 0 ≤ price d 0 p F v i := by
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    unfold charge
    split <;> positivity
  exact ⟨∑ i, price d 0 p F v i,hessian_rows le_rfl
    (sum_nonneg fun i _ => b i) (fun i => single_le_sum (f:=price d 0 p F v) (fun j _ => b j)
      (mem_univ i))⟩

theorem repeated_matrix (r : ℕ) [NeZero r]
    (h : ∀ u, ContDiffAt ℝ 2 (F u) (sample (p u) v)) :
    Intertwines Prod.fst (Coordinates.matrix (action p F) v)
      (Coordinates.matrix (repeated r p F) (duplicate I r v)) := by
  obtain ⟨_,a⟩ := finite_price p F v
  rw [← hessian_periodic h]
  have t := intertwines_box a (hessian_compatible h) r
  rw [tiled_hessian r h] at t
  exact t

end Sheets

end KSVacuum.Hessian.Cover
