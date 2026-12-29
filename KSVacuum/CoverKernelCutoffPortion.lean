import KSVacuum.VarianceRootCongruence
import KSVacuum.VarianceSymmetryGerm

/-!
# Locality of all rooted heat coefficients as differential expressions
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Perturbed.Variance.Roots

open Filter Topology
variable {I : Type} [Fintype I] {x : I → ℝ}
  {U V A B : Fields I}

/-- Changing either input away from the evaluation point does not affect
any iterated rooted coefficient. No regularity outside the germ is required. -/
theorem portion_local (h : ∀ j, U j =ᶠ[𝓝 x] V j) (s : ℕ) :
    ∀ (r : ℕ) {A B : Fields I}, (∀ j, A j =ᶠ[𝓝 x] B j) →
      portion U A s r =ᶠ[𝓝 x] portion V B s r := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro r A B a
    cases s with
    | zero => rw [seed,seed]; exact a r
    | succ s =>
      have e := germ_lap (ih s (by omega) r a)
      have q : (fun y => ∑ b ∈ range (s+1), ∑ i ∈ range (r+1),
          join (portion U A b i) (coeff U (s-b) (r-i)) y) =ᶠ[𝓝 x]
          (fun y => ∑ b ∈ range (s+1), ∑ i ∈ range (r+1),
          join (portion V B b i) (coeff V (s-b) (r-i)) y) := by
        apply germ_total
        intro b hb
        rw [mem_range] at hb
        apply germ_total
        intro i _
        rw [← all_roots U,← all_roots V]
        exact germ_join (ih b hb i a) (ih (s-b) (by omega) (r-i) h)
      filter_upwards [e,q] with y hy hq
      apply mul_left_cancel₀ (show 2*((s:ℝ)+1) ≠ 0 by positivity)
      rw [step,step,hy,hq]

theorem part_local (h : ∀ j, U j =ᶠ[𝓝 x] V j) (a : ∀ j, A j =ᶠ[𝓝 x] B j)
    (n : ℕ) : part U A n =ᶠ[𝓝 x] part V B n :=
  germ_total (range (n+1)) (a := fun i => portion U A i (n-i))
    (b := fun i => portion V B i (n-i)) fun i _ => portion_local h i (n-i) a

end KSVacuum.Perturbed.Variance.Roots
