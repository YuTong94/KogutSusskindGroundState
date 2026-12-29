import KSVacuum.VarianceRootImplicit

/-!
# Operator derivatives of a matrix inverse with no dimension factor
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}

def reciprocalCost (K : ℕ → ℝ) (B : ℝ) :=
  implicitCost (fun n => mixedProduct K (fun _ => max B 1) n + 1) B B

theorem Costed.reciprocal [CompleteSpace F] {u : E → F →L[ℝ] F}
    (a : Costed K z u) (h : ∀ᶠ y in 𝓝 z, (u y).IsInvertible)
    (e : ‖(u z).inverse‖ ≤ B) : Costed (reciprocalCost K B) z (fun y => (u y).inverse) := by
  let T := fun y : E × (F →L[ℝ] F) => (u y.1).comp y.2 - ContinuousLinearMap.id ℝ F
  have i := h.self_of_nhds
  have s : ContDiffAt ℝ ∞ (fun y => (u y).inverse) z :=
    i.contDiffAt_map_inverse.comp z a.smooth
  have l : ‖ContinuousLinearMap.id ℝ F‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by rw [one_mul]; exact le_rfl
  have v := Costed.linear_map (z := (z,(u z).inverse))
    (ContinuousLinearMap.snd ℝ E (F →L[ℝ] F)) e snd_cost
  have t : Costed (fun n => mixedProduct K (fun _ => max B 1) n + 1) (z,(u z).inverse) T :=
    ((a.first _).compose v).sub (Costed.constant _ l)
  refine cost_implicit t s e ((norm_nonneg _).trans e)
    (h.mono fun y hy => sub_eq_zero.mpr hy.self_comp_inverse) ?_
  intro y
  let L := ContinuousLinearMap.compL ℝ F F F (u z)
  have j : HasFDerivAt (fun y => T (z,y)) L (u z).inverse :=
    L.hasFDerivAt.sub_const (ContinuousLinearMap.id ℝ F)
  have d : (u z).inverse.comp (L y) = y := by
    ext w
    exact i.inverse_apply_self (y w)
  rw [j.fderiv]
  exact (congrArg norm d.symm).le.trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right e (norm_nonneg _)))

variable {I : Type} [Fintype I] [DecidableEq I] {Q : E → Mat I}

theorem Costed.matrix_inverse (a : Costed K z (fun y => linear (Q y)))
    (h : ∀ᶠ y in 𝓝 z, (Q y).det ≠ 0) (e : ‖linear (Q z)⁻¹‖ ≤ B) :
    Costed (reciprocalCost K B) z (fun y => linear (Q y)⁻¹) := by
  have b : ∀ᶠ y in 𝓝 z, (linear (Q y)).IsInvertible ∧
      (linear (Q y)).inverse = linear (Q y)⁻¹ :=
    h.mono fun _ l => linear_inverse (isUnit_iff_ne_zero.mpr l)
  exact (a.reciprocal (b.mono fun _ q => q.1) (by rw [b.self_of_nhds.2]; exact e)).replace
    (b.mono fun _ q => q.2.symm)

end KSVacuum.Perturbed.Variance.Roots
