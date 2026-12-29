import KSVacuum.VarianceSymmetryDiagonal
import KSVacuum.VarianceSymmetryInputs
import KSVacuum.VarianceSymmetryRoots
import KSVacuum.VarianceRootPull

/-!
# Root-by-root transport through recentering, the inverse Morse chart and the variance expansion
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Roots

section
variable {I J : Type} [Fintype I] [Fintype J] {T : (I → ℝ) →L[ℝ] (I → ℝ)}
  {p q : (I → ℝ) → I → ℝ} {U W : Fields I} {D E : J → Fields I}

theorem Orthogonal.split_germ (h : Orthogonal T) (s : Split p U D) (t : Split q W E)
    (e : ∀ j, ∀ i ≤ 3, E j i =ᶠ[𝓝 0] D j i ∘ T) (j : J) (z : ℝ) :
    contribution W (E j) z = contribution U (D j) z := by
  refine h.contribution_germ s.data (s.valid j) t.data (t.valid j) ?_ (e j) z
  intro i hi
  rw [s.together,t.together]
  exact germ_total univ (a := fun j => E j i) (b := fun j => D j i ∘ T)
    (fun j _ => e j i hi)

end

open Matrix Hessian Hessian.Coordinates Radial
variable {I : Type} [Fintype I] [DecidableEq I] (A : I → Triple →L[ℝ] Triple)
  {f g : Space I → ℝ} {R α c M V L : ℝ} {k : ℕ} {G : Hessian.Grid (I × Fin 3)}
  (p : Well G α c M V R L k f) (q : Well G α c M V R L k g)
  (r : 0 < R) (b : R ≤ cubeSize V α c M L k)
  (hf : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ f x)
  (hg : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ g x)
  (e : Hessian.Coordinates.point R g = blocks A (Hessian.Coordinates.point R f)) (h : f =ᶠ[𝓝 (Hessian.Coordinates.point R f)] g ∘ blocks A)
  (a : ∀ i, Orthogonal (A i))

variable {J : Type} {D E : J → Fields (I × Fin 3)}
  (u : ∀ j, ∀ i ≤ 3, D j i =ᶠ[𝓝 (Hessian.Coordinates.point R f)] E j i ∘ blocks A)
include p q r b hf hg e h a u

theorem branch_germ (j : J ⊕ I) (i : ℕ) (v : i ≤ 3) :
    branch R f D j i =ᶠ[𝓝 0] branch R g E j i ∘ blocks A := by
  cases j with
  | inl j => exact shifted_germ e (u j i v)
  | inr j =>
    by_cases w : i = 0
    · subst i
      exact diagonal_germ A p q r b hf hg e h a j
    simp only [branch,Sum.elim_inr,ite_eq_right w]
    exact EventuallyEq.rfl

theorem pull_germ (j : J ⊕ I) (i : ℕ) (v : i ≤ 3) :
    pull V α c M R k f D j i =ᶠ[𝓝 0] pull V α c M R k g E j i ∘ blocks A := by
  have d := blocks_orthogonal A a
  have l := p.clip_pos r
  have y := truncate_near (I := I) l 0 (by rw [norm_zero]; exact half_pos l)
  have t : Tendsto (blocks A) (𝓝 0) (𝓝 0) := by simpa using (blocks A).continuous.tendsto 0
  have c := (stationary_inverse p r b hf).1
  filter_upwards [y,t.eventually y,inverse_germ p q r b hf e h d,
    c.eventually (branch_germ A p q r b hf hg e h a u j i v)] with x m n u' w
  simp only [pull,Function.comp_apply,id_eq] at m n u' w ⊢
  rw [m,n,w,u']

theorem rooted_frame [Fintype J] {U W : Fields (I × Fin 3)}
    {l t : Space I → Space I}
    (s : Split l U (pull V α c M R k f D)) (z₀ : Split t W (pull V α c M R k g E))
    (j : J ⊕ I) (z : ℝ) :
    contribution U (pull V α c M R k f D j) z =
      contribution W (pull V α c M R k g E j) z :=
  (blocks_orthogonal A a).split_germ z₀ s (pull_germ A p q r b hf hg e h a u) j z

end KSVacuum.Perturbed.Variance
