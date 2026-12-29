import KSVacuum.VarianceSymmetryReindexPull

/-!
# Permutation of every raw and chart root through the contraction recursion
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Roots
section
variable {I J : Type} [Fintype I] [Fintype J] {T : (I → ℝ) →L[ℝ] (I → ℝ)}
  {p q : (I → ℝ) → I → ℝ} {U W : Fields I} {D E : J → Fields I}

theorem Orthogonal.reordered_part (h : Orthogonal T) (κ : Equiv.Perm J)
    (a : Split p U D) (b : Split q W E)
    (v : ∀ j i, D (κ j) i =ᶠ[𝓝 0] E j i ∘ T) (j : J) (i : ℕ) (hi : i ≤ 3) :
    part U (D (κ j)) i 0 = part W (E j) i 0 := by
  have e : ∀ r ≤ 3, U r =ᶠ[𝓝 0] W r ∘ T := by
    intro r _
    rw [a.together,b.together]
    have t := germ_total univ (a := fun j => D (κ j) r) (b := fun j => E j r ∘ T)
      (fun j _ => v j r)
    filter_upwards [t] with x hx
    exact (Equiv.sum_comp κ (fun j => D j r x)).symm.trans hx
  simpa only [Function.comp_apply,map_zero] using
    (h.part_germ b.data (b.valid j) e (fun r _ => v j r)
      a.data (a.valid (κ j)) i hi).eq_of_nhds

end

open Roots Matrix Hessian Hessian.Coordinates Radial
variable {I : Type} [Fintype I] [DecidableEq I] (σ : Equiv.Perm I)
  {f g : Space I → ℝ} {R α c M V L : ℝ} {k : ℕ} {G : Hessian.Grid (I × Fin 3)}
  (p : Well G α c M V R L k f) (q : Well G α c M V R L k g)
  (r : 0 < R) (b : R ≤ cubeSize V α c M L k)
  (hf : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ f x)
  (hg : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ g x)
  (a : ∀ x, g (reorder (Equiv.prodCongr σ (Equiv.refl (Fin 3))) x) = f x)

include p q r b hf hg a


variable {J : Type} [Fintype J] (κ : Equiv.Perm J) {D E : J → Fields (I × Fin 3)}
  (u : ∀ j i x, E j i (reorder (Equiv.prodCongr σ (Equiv.refl (Fin 3))) x) = D (κ j) i x)
include u

theorem reordered_root {U W : Fields (I × Fin 3)} {l t : Space I → Space I}
    (s : Split l U (pull V α c M R k f D)) (z : Split t W (pull V α c M R k g E))
    (j : J ⊕ I) (i : ℕ) (hi : i ≤ 3) :
    part U (pull V α c M R k f D (Equiv.sumCongr κ σ j)) i 0 =
      part W (pull V α c M R k g E j) i 0 :=
  (reorder_orthogonal _).reordered_part (Equiv.sumCongr κ σ) s z
    (reordered_pull σ p q r b hf hg a κ u) j i hi

end KSVacuum.Perturbed.Variance
