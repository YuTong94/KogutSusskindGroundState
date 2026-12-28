import KSVacuum.DysonTerms

/-!
# A global solution on the parameter interval

Uniform absolute convergence of the time-ordered derivative series
on a neighborhood of [0,1] gives the evolution equation. A continuous
generator on the interval is extended by constant endpoint values.
-/

noncomputable section
open Set Filter
namespace KSVacuum.Dyson

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  {G : ℝ → B} {M : ℝ} (ho : ‖(1:B)‖ ≤ 1) (hb : ∀ y, ‖G y‖ ≤ M)

def evolve (G : ℝ → B) (t : ℝ) := ∑' n, term G n t

include ho hb

theorem terms_summable (t : ℝ) : Summable (fun n => term G n t) :=
  .of_norm_bounded (Real.summable_pow_div_factorial (M*|t|)) fun n => term_bound ho hb n t

theorem split (t : ℝ) : evolve G t = 1 + ∑' n, term G (n+1) t :=
  (terms_summable ho hb t).tsum_eq_zero_add

theorem initial : evolve G 0 = 1 := by simp only [split ho hb,term_initial,tsum_zero,add_zero]

theorem evolution_deriv (hc : Continuous G) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (evolve G) (G t * evolve G t) t := by
  let u (n : ℕ) := M*((M*2)^n/n.factorial)
  have hm : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hu : Summable u := (Real.summable_pow_div_factorial (M*2)).mul_left M
  have l (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-2:ℝ) 2) :
      ‖G y * term G n y‖ ≤ u n := by
    apply (norm_mul_le _ _).trans
    have h : |y| ≤ 2 := (abs_lt.mpr hy).le
    apply (mul_le_mul (hb y) (term_bound ho hb n y) (norm_nonneg _) hm).trans
    unfold u
    gcongr
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (g := fun n => term G (n+1)) (g' := fun n s => G s * term G n s)
    (fun n s _ => term_deriv hc n s) l (y₀ := 0) (by constructor <;> norm_num)
    (by simp [term_initial]) (y := t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [(terms_summable ho hb t).tsum_mul_left] at h
  nth_rw 1 [show evolve G = fun s => 1 + ∑' n, term G (n+1) s from funext (split ho hb)]
  exact h.const_add 1

omit hb in
theorem exists_evolution (hc : ContinuousOn G (Icc (0:ℝ) 1)) :
    ∃ U : ℝ → B, U 0 = 1 ∧ ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt U (G t * U t) t := by
  let clamp (t : ℝ) := max 0 (min t 1)
  have h (t : ℝ) : clamp t ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have a : Continuous (G ∘ clamp) := hc.comp_continuous (by unfold clamp; fun_prop) h
  have b (t) : ‖(G ∘ clamp) t‖ ≤ C := hC _ (h t)
  refine ⟨_,initial ho b,fun t ht => ?_⟩
  have e := evolution_deriv ho b a ht
  rwa [show (G ∘ clamp) t = G t by simp [clamp,min_eq_left ht.2,max_eq_right ht.1]] at e

end KSVacuum.Dyson
