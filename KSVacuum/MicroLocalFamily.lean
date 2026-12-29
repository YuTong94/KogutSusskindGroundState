import KSVacuum.VarianceRootProjections
import KSVacuum.VarianceRootCalculus

/-!
# Derivative estimates for assembling fields and applying bounded linear maps
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open Perturbed.Variance.Roots
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {K : ℕ → ℝ} {f : E → F}

theorem cost_family {J : Type} [Fintype J] [Nonempty J] {P : E → J → F}
    (d : ∀ j, Costed K x (fun y => P y j)) : Costed K x P := by
  have a : ContDiffAt ℝ ∞ P x := contDiffAt_pi.mpr fun j => (d j).smooth
  refine ⟨a,fun n => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty J›
  have p := (d i).nonneg n
  apply ContinuousMultilinearMap.opNorm_le_bound p
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let L : (J → F) →L[ℝ] F := ContinuousLinearMap.proj j
  change ‖(L.compContinuousMultilinearMap (iteratedFDeriv ℝ n P x)) v‖ ≤ _
  rw [← L.iteratedFDeriv_comp_left a (by simp)]
  exact ((iteratedFDeriv ℝ n (fun y => P y j) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((d j).bound n) (by positivity))

theorem cost_linear (v : Costed K x f) (L : F →L[ℝ] G) {D : ℝ} (h : ‖L‖ ≤ D) :
    Costed (fun n => D*K n) x (L ∘ f) := by
  refine ⟨L.contDiff.contDiffAt.comp x v.smooth,fun n => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left v.smooth (by simp)).trans
    (mul_le_mul h (v.bound n) (norm_nonneg _) ((norm_nonneg L).trans h))

theorem cost_compact [FiniteDimensional ℝ E] (d : ContDiff ℝ ∞ f) :
    ∃ K : ℕ → ℝ, ∀ x, ‖x‖ ≤ 1 → Costed K x f := by
  have h (n : ℕ) := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn
    (d.continuous_iteratedFDeriv (show (n:WithTop ℕ∞) ≤ ∞ by simp)).continuousOn
  choose A b using h
  exact ⟨A,fun y hy => ⟨d.contDiffAt,fun n => b n y (by simpa using hy)⟩⟩

end KSVacuum.Physical.MicroEuler.Locality
