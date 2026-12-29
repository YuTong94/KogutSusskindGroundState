import KSVacuum.LocalJetInverseMap

/-!
# The first variation of the determinant at the identity
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {i j : I} (p : 0 < α) {F : (I → ℝ) → I → ℝ}
  (geo : G.Growth V s) (hV : 0 ≤ V)
variable {H K : (I → ℝ) → Mat I} {u v : I → ℝ}
open Matrix
variable [DecidableEq I] {Z : ℝ → Mat I} {D : Mat I}

omit [Fintype I] [DecidableEq I] in
theorem moved_elsewhere {σ : Equiv.Perm I} (e : σ ≠ 1) (i : I) :
    ∃ j ≠ i, σ j ≠ j := by
  by_contra! b
  apply e
  ext j
  by_cases h : j = i
  · subst j
    by_contra v
    exact v (σ.injective (b (σ i) v))
  exact b j h

theorem determinant_linearization (D : Mat I) :
    (∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∑ i, (∏ j ∈ univ.erase i, (1 : Mat I) (σ j) j) • D (σ i) i) = D.trace := by
  rw [sum_eq_single (1 : Equiv.Perm I)]
  · simp [Matrix.trace,Matrix.one_apply]
  · intro σ _ hs
    have v (i : I) : (∏ j ∈ univ.erase i, (1 : Mat I) (σ j) j) = 0 := by
      obtain ⟨j,hj,q⟩ := moved_elsewhere hs i
      exact prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩) (Matrix.one_apply_ne q)
    simp only [v,zero_smul,sum_const_zero,mul_zero]
  exact fun h => (h (mem_univ _)).elim

theorem determinant_at_one (e : Z 0 = 1)
    (h : ∀ i j, HasDerivAt (fun t => Z t i j) (D i j) 0) :
    HasDerivAt (fun t => (Z t).det) D.trace 0 := by
  have d := HasDerivAt.fun_sum (u := univ) fun (σ : Equiv.Perm I) _ =>
    (HasDerivAt.fun_finsetProd (u := univ) fun i _ =>
      h (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  simp only [e,determinant_linearization] at d
  simp only [Matrix.det_apply']
  exact d

end KSVacuum.Hessian.Coordinates
