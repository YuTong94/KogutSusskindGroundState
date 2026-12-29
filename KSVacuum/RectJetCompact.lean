import KSVacuum.RectJetComposition

/-!
# Uniform bounds on a compact set and on maps constant off that set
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

theorem compact_bound {S : Set E} (s : IsCompact S) {f : E → F} (h : ContDiff ℝ n f) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i : ℕ, i ≤ n → ∀ x ∈ S, ‖iteratedFDeriv ℝ i f x‖ ≤ K := by
  have u (j : Fin (n+1)) : ∃ K : ℝ, ∀ x ∈ S, ‖iteratedFDeriv ℝ j.val f x‖ ≤ K :=
    s.exists_bound_of_continuousOn (h.continuous_iteratedFDeriv
      (by exact_mod_cast (show j.val ≤ n by omega))).continuousOn
  choose M b using u
  refine ⟨max 1 (∑ j, |M j|),le_max_left _ _,fun i l x p => ?_⟩
  let j : Fin (n+1) := ⟨i,by omega⟩
  exact (b j x p).trans ((le_abs_self _).trans
    ((single_le_sum (f := fun j => |M j|) (fun i _ => abs_nonneg _) (mem_univ j)).trans
      (le_max_right _ _)))

theorem eventually_constant {S : Set E} (s : IsCompact S) {f : E → F} (h : ContDiff ℝ n f)
    (b : ∀ x, ‖f x‖ ≤ 1)
    (p : ∀ x ∉ S, f =ᶠ[𝓝 x] (fun _ => f x)) :
    ∃ K : ℝ, 1 ≤ K ∧ Control n f 1 K := by
  obtain ⟨K,a,t⟩ := compact_bound s h
  refine ⟨K,a,h,zero_le_one,zero_le_one.trans a,fun i u x => ?_⟩
  rw [one_mul]
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero,pow_zero]; exact b x
  | succ i =>
    by_cases r : x ∈ S
    · exact (t _ u x r).trans (le_self_pow₀ a (by omega))
    rw [((p x r).iteratedFDeriv ℝ (i+1)).eq_of_nhds,iteratedFDeriv_succ_const,Pi.zero_apply,
      norm_zero]
    exact pow_nonneg (zero_le_one.trans a) _

end KSVacuum.Haar.Forest.Rect.Jets
