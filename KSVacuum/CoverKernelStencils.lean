import KSVacuum.CoverKernelSeriesAction

/-!
# Summable local jet budgets on every finite repetition
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
open Coordinates Haar.Forest.Rect.Jets
open scoped ContDiff
variable {T I : Type} {A Ω : T → Type}
variable [Fintype I] [∀ t, Fintype (A t)] [∀ t, Fintype (Ω t)]
variable {F : ∀ t, Ω t → (A t → ℝ) → ℝ}
variable {v : I → ℝ} {n m l k r : ℕ} {α c C : ℝ} {d : I → Grid.Sites n m l}


theorem sample_norm {A : Type} [Fintype A] (p : A → Lift I) : ‖sample p‖ ≤ 1 := by
  apply (sample p).opNorm_le_bound zero_le_one
  intro v
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun a => norm_le_pi_norm v (p a).1

theorem action_bound {A Ω : Type} [Fintype A] [Fintype Ω] {F : Ω → (A → ℝ) → ℝ}
    (p : Ω → A → Lift I) (h : ∀ u, ContDiff ℝ n (F u))
    {b : Ω → ℝ} (u : r ≤ n) (w : ∀ i x, ‖iteratedFDeriv ℝ r (F i) x‖ ≤ b i) (v : I → ℝ) :
    ‖iteratedFDeriv ℝ r (action p F) v‖ ≤ ∑ i, b i := by
  have e (i : Ω) (_ : i ∈ univ) : ContDiff ℝ r (F i ∘ sample (p i)) :=
    ((h i).comp (sample (p i)).contDiff).of_le (by exact_mod_cast u)
  rw [show action p F = fun x => ∑ i, (F i ∘ sample (p i)) x from rfl,
    iteratedFDeriv_fun_sum_apply (x:=v) (fun i u => (e i u).contDiffAt)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [(sample (p i)).iteratedFDeriv_comp_right (h i) v
    (by exact_mod_cast u : (r : ℕ∞ω) ≤ n)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (w i _))
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => sample_norm _)

/-- A summable jet price before reading any of the periodic fields. -/
structure Stencils (n : ℕ) (F : ∀ t, Ω t → (A t → ℝ) → ℝ)
    (b : ℕ → ∀ t, Ω t → ℝ) : Prop where
  smooth : ∀ t i, ContDiff ℝ n (F t i)
  sum : ∀ j, j ≤ n → Summable (fun t => ∑ i, b j t i)
  bound : ∀ j, j ≤ n → ∀ t i x, ‖iteratedFDeriv ℝ j (F t i) x‖ ≤ b j t i

variable {b : ℕ → ∀ t, Ω t → ℝ}
variable (s : Stencils n F b) (p : ∀ t, Ω t → A t → Lift I)
include s

theorem Stencils.periodic :
    Majorized n (fun t => action (p t) (F t)) (fun j t => ∑ i, b j t i) := by
  refine ⟨fun t => ?_,s.sum,fun _ u t => action_bound _ (s.smooth t) u (s.bound _ u t)⟩
  unfold action
  exact ContDiff.sum fun i _ => (s.smooth t i).comp (sample (p t i)).contDiff

theorem Stencils.tiled (r : ℕ) [NeZero r] :
    Majorized n (fun t => repeated r (p t) (F t))
      (fun j t => (Fintype.card (Grid.Sites r r r) : ℝ) * ∑ i, b j t i) := by
  have h : Stencils (A:=A) n (fun t (u : Ω t × Grid.Sites r r r) => F t u.1)
      (fun j t u => b j t u.1) := by
    refine ⟨fun t u => s.smooth t u.1,?_,fun j u t i => s.bound j u t i.1⟩
    intro j u
    simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    exact (s.sum j u).mul_left _
  have e := h.periodic (fun t => Sheets.tiled r (p t))
  simpa only [repeated,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using e

end Sheets

end KSVacuum.Hessian.Cover
