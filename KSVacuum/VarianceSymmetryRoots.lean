import KSVacuum.VarianceSymmetryGerm
import KSVacuum.VarianceRootExpansion
import KSVacuum.VarianceRootPolynomial

/-!
# Covariance of every rooted contraction and the distinguished first-operand recursion
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Roots
namespace Orthogonal
variable {I : Type} [Fintype I] {T : (I → ℝ) →L[ℝ] (I → ℝ)}
  {x : I → ℝ} {p q : (I → ℝ) → I → ℝ} {U W A B : Fields I} {s r m : ℕ}
  (h : Orthogonal T) (d : Data p U) (a : Data p A)
  (e : ∀ i ≤ m, W i =ᶠ[𝓝 x] U i ∘ T) (v : ∀ i ≤ m, B i =ᶠ[𝓝 x] A i ∘ T)
include h d a e v

theorem term_germ (t : Term s r) (hr : r ≤ m) :
    t.evaluate W B =ᶠ[𝓝 x] t.evaluate U A ∘ T := by
  induction t generalizing A B with
  | vertex r =>
    rw [Term.evaluate,Term.evaluate]
    exact v r hr
  | close t ih =>
    have l := germ_lap (ih a v hr)
    rw [h.pull_lap (t.regular d a).smooth] at l
    rw [Term.evaluate,Term.evaluate]
    exact l
  | attach t u ih jh =>
    have l := germ_join (ih a v (by omega)) (jh d e (by omega))
    rw [h.pull_join (t.regular d a).smooth (u.regular d d).smooth] at l
    rw [Term.evaluate,Term.evaluate]
    exact l

theorem code_germ (c : Code s r) (hr : r ≤ m) :
    c.value W B =ᶠ[𝓝 x] c.value U A ∘ T := by
  apply germ_total univ (a := fun i y => c.weight i * (c.term i).evaluate W B y)
    (b := fun i y => c.weight i * (c.term i).evaluate U A (T y))
  intro i _
  filter_upwards [h.term_germ d a e v (c.term i) hr] with y hy
  rw [hy,Function.comp_apply]

variable (f : Data q W) (b : Data q B)
include f b

theorem portion_germ (s r : ℕ) (hr : r ≤ m) :
    portion W B s r =ᶠ[𝓝 x] portion U A s r ∘ T := by
  rw [← program_value f s r B b,← program_value d s r A a]
  exact h.code_germ d a e v _ hr

theorem part_germ (n : ℕ) (hn : n ≤ m) :
    part W B n =ᶠ[𝓝 x] part U A n ∘ T := by
  apply germ_total (range (n+1)) (a := fun s => portion W B s (n-s))
    (b := fun s => portion U A s (n-s) ∘ T)
  exact fun s _ => h.portion_germ d a e v f b s _ (by omega)

omit e v in
theorem contribution_germ (u : ∀ i ≤ 3, W i =ᶠ[𝓝 0] U i ∘ T)
    (w : ∀ i ≤ 3, B i =ᶠ[𝓝 0] A i ∘ T) (z : ℝ) :
    contribution W B z = contribution U A z := by
  refine sum_congr rfl fun n hn => congrArg (fun x => z^n*x) ?_
  rw [mem_range] at hn
  simpa only [Function.comp_apply,map_zero] using
    (h.part_germ d a u w f b n (by omega)).eq_of_nhds

end Orthogonal

end KSVacuum.Perturbed.Variance
