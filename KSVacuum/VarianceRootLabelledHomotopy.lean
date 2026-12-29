import KSVacuum.VarianceRootLabelled
import KSVacuum.MinimumPathTransfer
import KSVacuum.RectJetLine

/-!
# Passing flat coordinate entries through an open-interval homotopy
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A]
  {G : Hessian.Grid I} {c : A → I} {i j k : I} {M N T : Set I} {x : A → ℝ}
  {α β γ B C D V L : ℝ} {s n r : ℕ} {f g : (A → ℝ) → ℝ}
open MinimumPath Haar.Forest.Rect.Jets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ → ℝ} (q : (A → ℝ) →L[ℝ] E)
  (m : ContDiffAt ℝ ∞ (meanPath F) 0)
  (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, ContDiffAt ℝ ∞ (fun y => F y t) 0)
  (v : ∀ r, PathFormula F 0 r)

include m h v

theorem path_entry_bound (u : Fin r → A)
    (y : ∀ t ∈ Set.Ioo (0:ℝ) 1, |entry ((fun z => F z t) ∘ q) 0 u| ≤ B) :
    |entry (meanPath F ∘ q) 0 u| ≤ B := by
  have t := v r
  rw [entry,compose_right q (by rw [map_zero]; exact contDiffAt_infty.mp m r),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero,t.2,
    ContinuousMultilinearMap.integral_apply t.1,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume) measure_Ioo_lt_top
    (C := B) ?_).trans ?_
  · intro s hs
    have b := y s hs
    rw [entry,compose_right q (by rw [map_zero]; exact contDiffAt_infty.mp (h s hs) r),
      ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero] at b
    rw [Real.norm_eq_abs]
    exact b
  simp [Real.volume_real_Ioo]

theorem Labelled.mean (d : ∀ t ∈ Set.Ioo (0:ℝ) 1,
    Labelled G c α n B 0 i M ((fun z => F z t) ∘ q)) :
    Labelled G c α n B 0 i M (meanPath F ∘ q) := by
  have s : ContDiffAt ℝ ∞ (meanPath F ∘ q) 0 :=
    ContDiffAt.comp 0 (by rw [map_zero]; exact m) q.contDiff.contDiffAt
  refine ⟨⟨s,(d (1/2) (by constructor <;> norm_num)).price,?_,?_⟩,?_⟩
  · intro r e u
    exact path_entry_bound q m h v u fun t ht => (d t ht).test.bound r e u
  · intro r e u a
    exact path_entry_bound q m h v u fun t ht => (d t ht).leg e u a
  intro j hj r e u
  exact path_entry_bound q m h v u fun t ht => (d t ht).mark j hj r e u

end KSVacuum.Perturbed.Variance.Roots
