import KSVacuum.RootedJetProduct
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# Polarization of the first nonzero product degree
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Haar.Forest.Rect.Jets
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {z : E} {n r m : ℕ} {u v : E → F} {p q : F → H} {f g : E → ℝ}

theorem multilinear_mixed (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
    (V : Fin n → E) :
    iteratedFDeriv ℝ n (fun x => T (fun _ => x)) 0 V =
      ∑ σ : Equiv.Perm (Fin n), T (fun i => V (σ i)) := by
  let P : FormalMultilinearSeries ℝ E ℝ := Pi.single n T
  have a : P n = T := Pi.single_eq_same ..
  have b (i : ℕ) (h : i ≠ n) : P i = 0 := Pi.single_eq_of_ne h _
  have l : HasFPowerSeriesOnBall (fun x => T (fun _ => x)) P 0 ⊤ := by
    refine ⟨?_,by simp,?_⟩
    · rw [P.radius_eq_top_of_forall_image_add_eq_zero (n+1) (fun m => b _ (by omega))]
    intro y _
    rw [zero_add,← a]
    exact hasSum_single n (fun i e => by rw [b i e]; rfl)
  rw [l.iteratedFDeriv_eq_sum_of_completeSpace,a]

theorem linear_mixed (L : Fin n → E →L[ℝ] ℝ) (V : Fin n → E) :
    iteratedFDeriv ℝ n (fun x => ∏ i, L i x) 0 V =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, L i (V (σ i)) :=
  multilinear_mixed ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap L) V

theorem FlatJet.tangent (a : FlatJet 0 1 f) :
    MatchJet 0 1 f (fun x => fderiv ℝ f 0 x) := by
  have e : f 0 = 0 := by
    simpa using congrArg (fun L => L (fun _ => (0:E))) (a.zero 0 (by omega))
  refine ⟨a.smooth,(fderiv ℝ f 0).contDiff.contDiffAt,?_⟩
  intro i hi
  ext v
  interval_cases i
  · simp [e]
  simp only [iteratedFDeriv_one_apply,ContinuousLinearMap.fderiv]

theorem FlatJet.product_mixed {u : Fin n → E → ℝ} (a : ∀ i, FlatJet 0 1 (u i))
    (V : Fin n → E) :
    iteratedFDeriv ℝ n (fun x => ∏ i, u i x) 0 V =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, fderiv ℝ (u i) 0 (V (σ i)) := by
  have h := product_jet (s := univ) (fun i _ => a i)
    (v := fun i x => fderiv ℝ (u i) 0 x)
    (fun i _ => first ((a i).tangent.right) (map_zero _)) (fun i _ => (a i).tangent)
  rw [card_univ,Fintype.card_fin] at h
  rw [h.eq n le_rfl]
  exact linear_mixed (fun i => fderiv ℝ (u i) 0) V

end KSVacuum.Perturbed.Variance.Roots
