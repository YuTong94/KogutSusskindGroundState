import KSVacuum.VarianceRootRepeatedBlock
import KSVacuum.VarianceRootPull
import KSVacuum.CoverKernelRepeatOpen

/-!
# The inverse chart and every pulled input under physical scalar repetition
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Hessian.Cover Perturbed.Radial
open scoped MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {G : Hessian.Grid (I × Fin 3)} {H : Hessian.Grid (J × Fin 3)} {ρ : J → I}
  {α β B C V c M L R P : ℝ} {k : ℕ}
  {f : Space I → ℝ} {g : Space J → ℝ}
  (a : Well G α c M V R L k f) (b : Well H α c M V R L k g)
  (r : 0 < R) (s : R ≤ cubeSize V α c M L k) (p : 0 < β)
  (u : ∀ x ∈ closedBall 0 R, Spatial G β 11 B x f)
  (w : ∀ x ∈ closedBall 0 R, Spatial H β 11 B x g)
  (e : ∀ x ∈ closedBall 0 R, Coordinates.force g (x ∘ fun t => (ρ t.1,t.2)) =
    Coordinates.force f x ∘ fun t : J × Fin 3 => (ρ t.1,t.2))
  (d : Apart (fun t : J × Fin 3 => (ρ t.1,t.2)) H P)

include a b r s e

theorem repeated_inverse (x : Space I) :
    inverseField R g (truncate (clipRadius V α c M R k) (x ∘ fun t => (ρ t.1,t.2))) =
      inverseField R f (truncate (clipRadius V α c M R k) x) ∘
        fun t : J × Fin 3 => (ρ t.1,t.2) := by
  have m := (contractions r.le s).2
  obtain ⟨hx,y⟩ := a.averaged_family.inner_inverse m (half_pos r) _ (truncate_mem (a.clip_pos r) x)
  have t := repeated_chart a b (copy_stationary a b e) (copy_hessian_at a b e) hx
  rw [y] at t
  have v := ball_subset_closedBall (repeated_inside (fun t : J × Fin 3 => (ρ t.1,t.2)) hx)
  change back (chart (averaged R g)) (closedBall 0 (R/2))
    ((truncate (clipRadius V α c M R k) x) ∘ fun t : J × Fin 3 => (ρ t.1,t.2)) = _
  rw [← t,back_eq (b.averaged_family.inverse m).1 v]
  rfl

variable {K U : Type} {W : K → Fields (I × Fin 3)} {W' : U → Fields (J × Fin 3)} {τ : U → K}

include p u w d in
theorem repeated_pull (z : ∀ i r x, W' i r (x ∘ fun t => (ρ t.1,t.2)) = W (τ i) r x)
    (x : Space I) (j : U ⊕ J) (n : ℕ) :
    |pull V α c M R k f W (Sum.map τ ρ j) n x -
      pull V α c M R k g W' j n (x ∘ fun t => (ρ t.1,t.2))| ≤
        repeatedBlockCost V α c M β B R k * exp (-repeatedBlockRate V α c M β B R k * P) := by
  let y := inverseField R f (truncate (clipRadius V α c M R k) x)
  have hy : y ∈ ball 0 (R/2) :=
    (a.averaged_family.inner_inverse (contractions r.le s).2 (half_pos r)
      _ (truncate_mem (a.clip_pos r) x)).1
  have l := copy_stationary a b e
  have q := mul_nonneg (repeated_block_range a r p u).2 (exp_pos (-repeatedBlockRate V α c M β B R k*P)).le
  simp only [pull,Function.comp_apply,repeated_inverse a b r s e]
  cases j with
  | inl i =>
    simp only [Sum.map_inl,branch,Sum.elim_inl,Coordinates.shifted,l]
    have t := z i n (Coordinates.point R f + y)
    exact ((congrArg abs (sub_eq_zero.mpr t.symm)).trans abs_zero).le.trans q
  | inr i =>
    simp only [Sum.map_inr,branch,Sum.elim_inr]
    split
    · exact repeated_block a b r s p u w l (copy_hessian_at a b e) d hy i
    rwa [sub_self,abs_zero]

end KSVacuum.Perturbed.Variance.Roots
