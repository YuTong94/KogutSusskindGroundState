import KSVacuum.VarianceRootCalculus
import KSVacuum.RectJetLine

/-!
# Constants, projections, and linear substitutions for mixed derivative estimates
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

theorem fst_cost : ‖ContinuousLinearMap.fst ℝ E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact norm_fst_le x

theorem snd_cost : ‖ContinuousLinearMap.snd ℝ E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact norm_snd_le x

namespace Costed

theorem constant (z : E) {b : F} (e : ‖b‖ ≤ B) : Costed (fun _ => B) z (fun _ => b) := by
  refine ⟨contDiffAt_const,fun n => ?_⟩
  cases n with
  | zero => rw [norm_iteratedFDeriv_zero]; exact e
  | succ n =>
    rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
    exact (norm_nonneg _).trans e

theorem linear_map (q : E →L[ℝ] F) (e : ‖q z‖ ≤ B) (l : ‖q‖ ≤ 1) :
    Costed (fun _ => max B 1) z q := by
  refine ⟨q.contDiff.contDiffAt,fun n => ?_⟩
  cases n with
  | zero => rw [norm_iteratedFDeriv_zero]; exact e.trans (le_max_left ..)
  | succ n =>
    apply le_trans _ (le_max_right ..)
    cases n with
    | zero => rw [norm_iteratedFDeriv_one,q.fderiv]; exact l
    | succ n => rw [Jet.linear_high _ _ (by omega),norm_zero]; exact zero_le_one

theorem ident (e : ‖z‖ ≤ B) : Costed (fun _ => max B 1) z id :=
  linear_map (ContinuousLinearMap.id ℝ E) e (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v => by rw [one_mul]; exact le_rfl)

theorem pre {x : H} (T : H →L[ℝ] E) (a : Costed K (T x) u) (e : ‖T‖ ≤ 1) :
    Costed K x (u ∘ T) := by
  refine ⟨a.smooth.comp _ T.contDiff.contDiffAt,fun n => ?_⟩
  rw [Haar.Forest.Rect.Jets.compose_right T (a.smooth.of_le (by simp))]
  apply le_trans _ (a.bound n)
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _)
      (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => e)))

theorem first (a : Costed K z u) (w : H) : Costed K (z,w) (fun t => u t.1) :=
  a.pre (ContinuousLinearMap.fst ℝ E H) fst_cost

theorem second (a : Costed K z u) (w : H) : Costed K (w,z) (fun t => u t.2) :=
  a.pre (ContinuousLinearMap.snd ℝ H E) snd_cost

theorem read {I : Type} [Fintype I] {f : E → I → ℝ}
    (a : Costed K z f) (i : I) : Costed K z (fun y => f y i) :=
  a.post (ContinuousLinearMap.proj i) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v => by rw [one_mul]; exact norm_le_pi_norm v i)

theorem evaluate {f : E → F →L[ℝ] H} (a : Costed K z f) {w : F} (e : ‖w‖ ≤ 1) :
    Costed K z (fun y => f y w) := by
  refine ⟨a.smooth.clm_apply contDiffAt_const,fun n => ?_⟩
  exact (norm_iteratedFDeriv_clm_apply_const a.smooth (by simp)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) e).trans (a.bound n))

end Costed

end KSVacuum.Perturbed.Variance.Roots
