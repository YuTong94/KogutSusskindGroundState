import KSVacuum.VarianceSymmetryReindex
import KSVacuum.VarianceSymmetryBranch

/-!
# Changing the root labels through the inverse Morse map
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Roots Matrix Hessian Hessian.Coordinates Radial
variable {I : Type} [Fintype I] [DecidableEq I] (σ : Equiv.Perm I)
  {f g : Space I → ℝ} {R α c M V L : ℝ} {k : ℕ} {G : Hessian.Grid (I × Fin 3)}
  (p : Well G α c M V R L k f) (q : Well G α c M V R L k g)
  (r : 0 < R) (b : R ≤ cubeSize V α c M L k)
  (hf : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ f x)
  (hg : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ g x)
  (a : ∀ x, g (reorder (Equiv.prodCongr σ (Equiv.refl (Fin 3))) x) = f x)

include p q r b hf hg a

theorem reordered_diagonal (i : I) :
    diagBlock R f (σ i) =ᶠ[𝓝 0] diagBlock R g i ∘ reorder (Equiv.prodCongr σ (Equiv.refl (Fin 3))) := by
  let τ := Equiv.prodCongr σ (Equiv.refl (Fin 3))
  have d := reorder_orthogonal τ
  have e := reorder_point τ p q a
  have h : f =ᶠ[𝓝 (Hessian.Coordinates.point R f)] g ∘ reorder τ :=
    Eventually.of_forall fun x => (a x).symm
  have l : Tendsto (reorder τ) (𝓝 0) (𝓝 0) := by simpa using (reorder τ).continuous.tendsto 0
  have v := ball_mem_nhds (0 : Space I) (half_pos r)
  filter_upwards [(forward_frame q r e h d).eventually_nhds,v,l.eventually v,
    averaged_hessian q r e h] with x w m n u
  have f₀ := (p.forward_smooth hf x m).differentiableAt (by simp)
  have g₀ := (q.forward_smooth hg _ n).differentiableAt (by simp)
  have j := d.jacD_frame f₀ g₀ w
  have y := q.averaged_family
  simp only [diagBlock,Function.comp_apply,chartEntry,u,j]
  exact sum_congr rfl fun c _ => reorder_log τ (y.definite (ball_subset_closedBall n))
    (fun t ht => unit_of_lower (blend_lower y (contractions r.le b).2 n g₀ ht)) (i,c)

variable {J : Type} (κ : Equiv.Perm J) {D E : J → Fields (I × Fin 3)}
  (u : ∀ j i x, E j i (reorder (Equiv.prodCongr σ (Equiv.refl (Fin 3))) x) = D (κ j) i x)
include u

theorem reordered_branch (j : J ⊕ I) (i : ℕ) :
    branch R f D (Equiv.sumCongr κ σ j) i =ᶠ[𝓝 0]
      branch R g E j i ∘ reorder (Equiv.prodCongr σ (Equiv.refl (Fin 3))) := by
  cases j with
  | inl j =>
    exact shifted_germ (reorder_point _ p q a) (Eventually.of_forall fun x => (u j i x).symm)
  | inr j =>
    change (if i = 0 then diagBlock R f (σ j) else fun _ => 0) =ᶠ[𝓝 0]
      (if i = 0 then diagBlock R g j else fun _ => 0) ∘ _
    split
    · exact reordered_diagonal σ p q r b hf hg a j
    exact EventuallyEq.rfl

theorem reordered_pull (j : J ⊕ I) (i : ℕ) :
    pull V α c M R k f D (Equiv.sumCongr κ σ j) i =ᶠ[𝓝 0]
      pull V α c M R k g E j i ∘ reorder (Equiv.prodCongr σ (Equiv.refl (Fin 3))) := by
  let τ := Equiv.prodCongr σ (Equiv.refl (Fin 3))
  have d := reorder_orthogonal τ
  have e := reorder_point τ p q a
  have h : f =ᶠ[𝓝 (Hessian.Coordinates.point R f)] g ∘ reorder τ :=
    Eventually.of_forall fun x => (a x).symm
  have l := p.clip_pos r
  have y := truncate_near (I := I) l 0 (by rw [norm_zero]; exact half_pos l)
  have t : Tendsto (reorder τ) (𝓝 0) (𝓝 0) := by simpa using (reorder τ).continuous.tendsto 0
  have c := (stationary_inverse p r b hf).1
  filter_upwards [y,t.eventually y,inverse_germ p q r b hf e h d,
    c.eventually (reordered_branch σ p q r b hf hg a κ u j i)] with x m n z w
  simp only [pull,Function.comp_apply,id_eq] at m n z w ⊢
  rw [m,n,w,z]

end KSVacuum.Perturbed.Variance
