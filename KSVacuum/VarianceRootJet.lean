import KSVacuum.VarianceRootCongruence

/-!
# Equality of mixed jets and its behavior under composition and derivatives
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {z : E} {n r : ℕ} {u v : E → F} {p q : F → H} {f g : E → ℝ}

structure MatchJet (z : E) (n : ℕ) (u v : E → F) : Prop where
  left : ContDiffAt ℝ ∞ u z
  right : ContDiffAt ℝ ∞ v z
  eq : ∀ r ≤ n, iteratedFDeriv ℝ r u z = iteratedFDeriv ℝ r v z

namespace MatchJet

theorem same (a : ContDiffAt ℝ ∞ u z) (n : ℕ) : MatchJet z n u u :=
  ⟨a,a,fun _ _ => rfl⟩

theorem shrink (a : MatchJet z n u v) (e : r ≤ n) : MatchJet z r u v :=
  ⟨a.left,a.right,fun _ h => a.eq _ (h.trans e)⟩

theorem value (a : MatchJet z n u v) : u z = v z := by
  simpa using congrArg (fun L => L (fun _ => (0:E))) (a.eq 0 (Nat.zero_le _))

theorem replacement {u' v' : E → F} (a : MatchJet z n u v)
    (b : u' =ᶠ[𝓝 z] u) (c : v' =ᶠ[𝓝 z] v) : MatchJet z n u' v' := by
  refine ⟨a.left.congr_of_eventuallyEq b,a.right.congr_of_eventuallyEq c,fun i hi => ?_⟩
  rw [(b.iteratedFDeriv ℝ i).eq_of_nhds,(c.iteratedFDeriv ℝ i).eq_of_nhds,a.eq _ hi]

theorem diff (a : MatchJet z (n+1) u v) :
    MatchJet z n (fderiv ℝ u) (fderiv ℝ v) := by
  refine ⟨a.left.fderiv_right (by simp),a.right.fderiv_right (by simp),?_⟩
  intro i hi
  have e := a.eq (i+1) (by omega)
  rw [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_succ_eq_comp_right] at e
  exact (continuousMultilinearCurryRightEquiv' ℝ i E F).symm.injective e

theorem comp (a : MatchJet z n u v) (b : MatchJet (u z) n p q) :
    MatchJet z n (p ∘ u) (q ∘ v) := by
  have w : ContDiffAt ℝ ∞ q (v z) := a.value ▸ b.right
  refine ⟨b.left.comp _ a.left,w.comp _ a.right,fun i hi => ?_⟩
  rw [iteratedFDeriv_comp b.left a.left (by simp),iteratedFDeriv_comp w a.right (by simp),
      ← a.value,FormalMultilinearSeries.taylorComp,FormalMultilinearSeries.taylorComp]
  refine sum_congr rfl fun c _ => ?_
  have d : (fun j => ftaylorSeries ℝ u z (c.partSize j)) =
      (fun j => ftaylorSeries ℝ v z (c.partSize j)) :=
    funext fun j => a.eq _ ((c.partSize_le j).trans hi)
  have y : ftaylorSeries ℝ p (u z) c.length = ftaylorSeries ℝ q (u z) c.length :=
    b.eq _ (c.length_le.trans hi)
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition,
    FormalMultilinearSeries.compAlongOrderedFinpartition,d,y]

theorem post (a : MatchJet z n u v) (p : F → H) (b : ContDiffAt ℝ ∞ p (u z)) :
    MatchJet z n (p ∘ u) (p ∘ v) := a.comp (same b n)

theorem prod {u' v' : E → H} (a : MatchJet z n u v) (b : MatchJet z n u' v') :
    MatchJet z n (fun x => (u x,u' x)) (fun x => (v x,v' x)) := by
  have l := a.left.prodMk b.left
  have r := a.right.prodMk b.right
  refine ⟨l,r,fun i hi => ?_⟩
  ext y
  · have h := a.eq i hi
    let L := ContinuousLinearMap.fst ℝ F H
    change iteratedFDeriv ℝ i (L ∘ fun x => (u x,u' x)) z =
      iteratedFDeriv ℝ i (L ∘ fun x => (v x,v' x)) z at h
    rw [L.iteratedFDeriv_comp_left l (by simp),L.iteratedFDeriv_comp_left r (by simp)] at h
    exact congrArg (fun m => m y) h
  · have h := b.eq i hi
    let L := ContinuousLinearMap.snd ℝ F H
    change iteratedFDeriv ℝ i (L ∘ fun x => (u x,u' x)) z =
      iteratedFDeriv ℝ i (L ∘ fun x => (v x,v' x)) z at h
    rw [L.iteratedFDeriv_comp_left l (by simp),L.iteratedFDeriv_comp_left r (by simp)] at h
    exact congrArg (fun m => m y) h

end MatchJet

end KSVacuum.Perturbed.Variance.Roots
