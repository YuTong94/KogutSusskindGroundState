import KSVacuum.RootedJetSubstitution

/-!
# Cancellation of a nonsingular first derivative in an implicit Taylor equation
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Haar.Forest.Rect.Jets
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {z : E} {n r m : ℕ} {u v : E → F} {p q : F → H} {f g : E → ℝ}

namespace MatchJet

theorem symm (a : MatchJet z n u v) : MatchJet z n v u :=
  ⟨a.right,a.left,fun i h => (a.eq i h).symm⟩

theorem trans {w : E → F} (a : MatchJet z n u v) (b : MatchJet z n v w) :
    MatchJet z n u w :=
  ⟨a.left,b.right,fun i h => (a.eq i h).trans (b.eq i h)⟩

theorem of_eq (l : ContDiffAt ℝ ∞ u z) (r : ContDiffAt ℝ ∞ v z) (a : u z = v z) :
    MatchJet z 0 u v := by
  refine ⟨l,r,fun i h => ?_⟩
  obtain rfl : i = 0 := by omega
  ext
  simp [a]

theorem subtract {u' v' : E → F} (a : MatchJet z n u v) (b : MatchJet z n u' v') :
    MatchJet z n (u-u') (v-v') := by
  refine ⟨a.left.sub b.left,a.right.sub b.right,fun i h => ?_⟩
  rw [iteratedFDeriv_sub_apply (a.left.of_le (by simp)) (b.left.of_le (by simp)),
    iteratedFDeriv_sub_apply (a.right.of_le (by simp)) (b.right.of_le (by simp)),a.eq i h,b.eq i h]

theorem linearized (a : MatchJet z n u v) (b : ContDiffAt ℝ ∞ p (u z))
    (h : MatchJet z (n+1) (p ∘ u) (p ∘ v)) :
    MatchJet z (n+1) (fderiv ℝ p (u z) ∘ u) (fderiv ℝ p (u z) ∘ v) := by
  have e := h.subtract (a.post_nonlinear b)
  have y (w : E → F) : p ∘ w - Hessian.Jet.nonlinear p (u z) ∘ w =
      (fderiv ℝ p (u z) ∘ w) := by
    funext t
    simp only [Pi.sub_apply,Function.comp_apply,Hessian.Jet.nonlinear,sub_sub_cancel]
  rwa [y,y] at e

theorem cancel (l : ContDiffAt ℝ ∞ u z) (r : ContDiffAt ℝ ∞ v z) (a : u z = v z)
    (b : ContDiffAt ℝ ∞ p (u z)) (e : Function.Injective (fderiv ℝ p (u z)))
    (h : MatchJet z n (p ∘ u) (p ∘ v)) : MatchJet z n u v := by
  induction n with
  | zero => exact of_eq l r a
  | succ n ih =>
    have t := (ih (h.shrink (Nat.le_succ n))).linearized b h
    refine ⟨l,r,fun i hi => ?_⟩
    have m := t.eq i hi
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ l (by simp),
      ContinuousLinearMap.iteratedFDeriv_comp_left _ r (by simp)] at m
    ext y
    exact e (congrArg (fun A => A y) m)

theorem assemble {I : Type} [Fintype I] {U V : E → I → F}
    (h : ∀ i, MatchJet z n (fun x => U x i) (fun x => V x i)) :
    MatchJet z n U V := by
  have l : ContDiffAt ℝ ∞ U z := contDiffAt_pi.mpr fun i => (h i).left
  have r : ContDiffAt ℝ ∞ V z := contDiffAt_pi.mpr fun i => (h i).right
  refine ⟨l,r,fun j hj => ?_⟩
  ext x i
  let L : (I → F) →L[ℝ] F := ContinuousLinearMap.proj i
  have a : iteratedFDeriv ℝ j (L ∘ U) z = iteratedFDeriv ℝ j (L ∘ V) z := (h i).eq j hj
  rw [L.iteratedFDeriv_comp_left l (by simp),L.iteratedFDeriv_comp_left r (by simp)] at a
  exact congrArg (fun m => m x) a

end MatchJet

end KSVacuum.Perturbed.Variance.Roots
