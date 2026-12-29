import KSVacuum.RootedJetProduct
import KSVacuum.ImplicitJetNonlinear

/-!
# How many derivatives of the inner function survive substitution
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Haar.Forest.Rect.Jets
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {z : E} {n r m : ℕ} {u v : E → F} {p q : F → H} {f g : E → ℝ}

theorem part_degree (a : OrderedFinpartition n) (j : Fin a.length) :
    a.partSize j + a.length ≤ n + 1 := by
  have s : ∑ i, a.partSize i = n := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr a.equivSigma
  have h : ∑ _i ∈ univ.erase j, (1:ℕ) ≤ ∑ i ∈ univ.erase j, a.partSize i :=
    sum_le_sum fun i _ => a.partSize_pos i
  rw [sum_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin,smul_eq_mul,
    mul_one] at h
  rw [← sum_erase_add _ a.partSize (mem_univ j)] at s
  omega

theorem MatchJet.post_flat (a : MatchJet z n u v) (b : ContDiffAt ℝ ∞ p (u z))
    (t : ∀ j, 0 < j → j ≤ m → iteratedFDeriv ℝ j p (u z) = 0) :
    MatchJet z (n+m) (p ∘ u) (p ∘ v) := by
  have w : ContDiffAt ℝ ∞ p (v z) := a.value ▸ b
  refine ⟨b.comp _ a.left,w.comp _ a.right,fun i hi => ?_⟩
  by_cases h : i = 0
  · subst i
    ext
    simp [a.value]
  rw [iteratedFDeriv_comp b a.left (by simp),iteratedFDeriv_comp w a.right (by simp),
      ← a.value,FormalMultilinearSeries.taylorComp,FormalMultilinearSeries.taylorComp]
  refine sum_congr rfl fun c _ => ?_
  by_cases y : c.length ≤ m
  · have e : ftaylorSeries ℝ p (u z) c.length = 0 := t _ (c.length_pos (by omega)) y
    ext x
    simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,e,
      zero_apply]
  have d : (fun j => ftaylorSeries ℝ u z (c.partSize j)) =
      (fun j => ftaylorSeries ℝ v z (c.partSize j)) :=
    funext fun j => a.eq _ (by have := part_degree c j; omega)
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition,
    FormalMultilinearSeries.compAlongOrderedFinpartition,d]

theorem FlatJet.precompose (a : FlatJet (u z) n p) (b : ContDiffAt ℝ ∞ u z) :
    FlatJet z n (p ∘ u) := by
  refine ⟨a.smooth.comp _ b,fun i h => ?_⟩
  rw [iteratedFDeriv_comp a.smooth b (by simp),FormalMultilinearSeries.taylorComp]
  refine sum_eq_zero fun c _ => ?_
  have e : ftaylorSeries ℝ p (u z) c.length = 0 := a.zero _ (c.length_le.trans_lt h)
  ext
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,e,
    zero_apply]

theorem MatchJet.post_nonlinear (a : MatchJet z n u v) (b : ContDiffAt ℝ ∞ p (u z)) :
    MatchJet z (n+1) (Hessian.Jet.nonlinear p (u z) ∘ u)
      (Hessian.Jet.nonlinear p (u z) ∘ v) := by
  apply a.post_flat (b.sub (fderiv ℝ p (u z)).contDiff.contDiffAt)
  intro i hi h
  obtain rfl : i = 1 := by omega
  have d := b.differentiableAt (by simp)
  have y := d.hasFDerivAt.sub (fderiv ℝ p (u z)).hasFDerivAt
  rw [sub_self] at y
  exact norm_eq_zero.mp (by rw [norm_iteratedFDeriv_one]; exact norm_eq_zero.mpr y.fderiv)

end KSVacuum.Perturbed.Variance.Roots
