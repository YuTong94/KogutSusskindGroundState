import KSVacuum.RectJetOperations
import KSVacuum.RectJetCompact

/-!
# Uniform bounds for smooth maps on a prescribed compact neighborhood
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Finset
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {n r : ℕ} {C D K L : ℝ}
variable {x : E} {f : E → F} {g : F → G}

structure Uniform (n : ℕ) (f : E → F) (S : Set E) (C : ℝ) : Prop where
  large : 1 ≤ C
  at_mem : ∀ x ∈ S, At n x f C 1

theorem uniform {S : Set E} (s : IsCompact S) (h : ∀ x ∈ S, ContDiffAt ℝ n f x) :
    ∃ C : ℝ, Uniform n f S C := by
  have u (j : Fin (n+1)) : ∃ K : ℝ, ∀ x ∈ S, ‖iteratedFDeriv ℝ j.val f x‖ ≤ K :=
    s.exists_bound_of_continuousOn fun x p => ((h x p).continuousAt_iteratedFDeriv
      (by exact_mod_cast (show j.val ≤ n by omega))).continuousWithinAt
  choose M b using u
  refine ⟨max 1 (∑ j, |M j|),le_max_left _ _,fun x p =>
    ⟨h x p,by positivity, zero_le_one,fun i l => ?_⟩⟩
  rw [one_pow,mul_one]
  let j : Fin (n+1) := ⟨i,by omega⟩
  exact (b j x p).trans ((le_abs_self _).trans
    ((single_le_sum (f := fun j => |M j|) (fun i _ => abs_nonneg _) (mem_univ j)).trans
      (le_max_right _ _)))

theorem Uniform.mono {S : Set E} (u : Uniform n f S C) (p : C ≤ K) :
    Uniform n f S K := ⟨u.large.trans p,fun x h => (u.at_mem x h).mono p le_rfl⟩

theorem Uniform.compose {S : Set F} (b : Uniform n g S C) (h : At n x f 1 D) (p : f x ∈ S) :
    At n x (g ∘ f) (n.factorial*C) D := by
  have q := b.at_mem _ p
  exact h.compose q.smooth q.size fun i t => by simpa only [one_pow,mul_one] using q.bound i t

theorem at_linear (q : E →L[ℝ] F) (u : ‖q‖ ≤ 1) (t : ‖q x‖ ≤ 1) :
    At n x q 1 1 := by
  refine ⟨q.contDiff.contDiffAt,zero_le_one,zero_le_one,fun i _ => ?_⟩
  rw [one_pow,mul_one]
  match i with
  | 0 => rw [norm_iteratedFDeriv_zero]; exact t
  | 1 => rw [norm_iteratedFDeriv_one,q.fderiv]; exact u
  | i+2 =>
    have h : iteratedFDeriv ℝ (i+2) q x = 0 := by
      ext v
      rw [iteratedFDeriv_succ_apply_right]
      simp [ContinuousLinearMap.fderiv,iteratedFDeriv_succ_const]
    rw [h,norm_zero]
    exact zero_le_one

end KSVacuum.Haar.Forest.Rect.Jets
