import KSVacuum.VarianceRootSquareCost

/-!
# Parameter derivatives of the nonsymmetric log determinant correction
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
open Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] {Q P : E → Mat I} {S : Set E}
variable [DecidableEq I] {G : Hessian.Grid I} {V α c U : ℝ} {k : ℕ}
  (geo : G.Growth V k) (v₀ : 0 ≤ V) (q : Localized G α c U (Q z))
  (s : IsOpen S) (e : z ∈ S) (h : ∀ y ∈ S, ContDiffAt ℝ ∞ (fun y => linear (Q y)) y)
  (u₀ : ∀ y ∈ S, (Q y).PosDef) (a : Costed K z (fun y => linear (Q y)))


theorem op_norm_inverse {H : Mat I} (l : 0 ≤ C) (a : ∀ w, ‖w‖ ≤ C * ‖H *ᵥ w‖) :
    ‖linear H⁻¹‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ l
  intro w
  have b := a (H⁻¹ *ᵥ w)
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (unit_of_lower a)),one_mulVec] at b
  exact b

def opCorrectionCost (K L : ℕ → ℝ) (C : ℝ) :=
  mixedProduct (reciprocalCost (fun n => 1*K n + 1*L n) C) (fun n => L n + K n)

include s e h a in
theorem op_correction_cost (d : ∀ y ∈ S, ContDiffAt ℝ ∞ (fun y => linear (P y)) y)
    (b : Costed L z (fun y => linear (P y))) (l : 0 ≤ C)
    (r : ∀ y ∈ S, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ w, ‖w‖ ≤ C*‖blend (Q y) (P y) t *ᵥ w‖) :
    Costed (opCorrectionCost K L C) z (fun y => linear (logCorrection (Q y) (P y))) := by
  apply cost_integral (U := fun y => traceCurve (Q y) (P y)) s e
  · intro y hy t ht
    let B : E × ℝ → Mat I := fun v => blend (Q v.1) (P v.1) v.2
    have u : ContDiffAt ℝ ∞ (fun v : E × ℝ => linear (Q v.1)) (y,t) :=
      (h y hy).comp (f := Prod.fst) (y,t) contDiffAt_fst
    have v : ContDiffAt ℝ ∞ (fun v : E × ℝ => linear (P v.1)) (y,t) :=
      (d y hy).comp (f := Prod.fst) (y,t) contDiffAt_fst
    have p : ContDiffAt ℝ ∞ (fun v => linear (B v)) (y,t) := by
      simp only [B,blend,op_add,op_scale]
      exact ((contDiffAt_const.sub contDiffAt_snd).smul u).add (contDiffAt_snd.smul v)
    simp only [traceCurve,op_mul,← linear_sub]
    exact (op_smooth_inverse p (unit_of_lower (r y hy t ht))).clm_comp (v.sub u)
  intro t ht
  have f : Costed (fun n => 1*K n + 1*L n) z (fun y => linear (blend (Q y) (P y) t)) := by
    simp only [blend,op_add,op_scale]
    exact (a.smul _ (by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; exact sub_le_self _ ht.1)).add
      (b.smul _ (by rw [abs_of_nonneg ht.1]; exact ht.2))
  have p : ∀ᶠ y in 𝓝 z, (blend (Q y) (P y) t).det ≠ 0 := by
    filter_upwards [s.mem_nhds e] with y hy
    exact unit_of_lower (r y hy t ht)
  simp only [traceCurve,op_mul,← linear_sub]
  exact (f.matrix_inverse p (op_norm_inverse l (r z e t ht))).compose (b.sub a)

end KSVacuum.Perturbed.Variance.Roots
