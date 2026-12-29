import KSVacuum.HessianChartTagLinear

/-!
# Combining volume-independent component estimates for the joint force
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x : I → ℝ}
variable {r : ℕ} (G : Grid I) (j : Fin r → I)
open Real
variable {α β B C V : ℝ} {s : ℕ} {K L : (Fin r → I) → ℝ}
variable {y : I → ℝ} {h : (I → ℝ) → ℝ}
open Metric
variable {G : Grid I} {c M R L₀ : ℝ}
open Matrix
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → (I → ℝ) → ℝ} {a : E}
variable {U W : E × (I → ℝ) → ℝ} {z : E × (I → ℝ)} (i : I)
  (u : ContDiffAt ℝ (↑(r+1 : ℕ)) U z) (v : ContDiffAt ℝ (↑(r+1 : ℕ)) W z)

structure ForceCost (r : ℕ) (U : E × (I → ℝ) → ℝ) (z : E × (I → ℝ)) (C : ℝ) : Prop where
  smooth : ContDiffAt ℝ (↑(r+1 : ℕ)) U z
  nonneg : 0 ≤ C
  estimate : ∀ i, ‖iteratedFDeriv ℝ r (tagged U i) z‖ ≤ C

namespace ForceCost
variable (hU : ForceCost r U z B) (hW : ForceCost r W z C)

include hU in
theorem mono (e : B ≤ C) : ForceCost r U z C :=
  ⟨hU.smooth,hU.nonneg.trans e,fun i => (hU.estimate i).trans e⟩

include hU hW in
theorem add : ForceCost r (U+W) z (B+C) := by
  refine ⟨hU.smooth.add hW.smooth,add_nonneg hU.nonneg hW.nonneg,fun i => ?_⟩
  rw [tagged_add i hU.smooth hW.smooth]
  exact (norm_add_le _ _).trans (add_le_add (hU.estimate i) (hW.estimate i))

include hU in
theorem scale (c : ℝ) : ForceCost r (c • U) z (|c| * B) := by
  refine ⟨contDiffAt_const.smul hU.smooth,mul_nonneg (abs_nonneg _) hU.nonneg,fun i => ?_⟩
  rw [tagged_scale i hU.smooth,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hU.estimate i) (abs_nonneg _)

theorem sum {A : Type} (S : Finset A) {H : A → E × (I → ℝ) → ℝ} {D : A → ℝ}
    (h : ∀ j ∈ S, ForceCost r (H j) z (D j)) :
    ForceCost r (∑ j ∈ S, H j) z (∑ j ∈ S, D j) := by
  refine ⟨by simpa only [← Finset.sum_apply] using ContDiffAt.sum (fun j hj => (h j hj).smooth),
    sum_nonneg (fun j hj => (h j hj).nonneg),fun i => ?_⟩
  rw [tagged_sum i S (fun j hj => (h j hj).smooth)]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j hj => (h j hj).estimate i)

theorem joint (h : ForceCost r (Function.uncurry F) z C) :
    ‖iteratedFDeriv ℝ r (jointForce F) z‖ ≤ C := by
  have d := h.smooth
  push_cast at d
  have e := joint_force_smooth (a := z.1) (x := z.2) d
  have p := h.nonneg
  refine ContinuousMultilinearMap.opNorm_le_bound p fun m =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let q : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change ‖(q.compContinuousMultilinearMap (iteratedFDeriv ℝ r (jointForce F) z)) m‖ ≤ _
  have u : q ∘ jointForce F =ᶠ[𝓝 z] tagged (Function.uncurry F) i := by
    filter_upwards [h.smooth.eventually (by simp)] with y hy
    exact joint_force_formula (a := y.1) (x := y.2) (hy.differentiableAt (by simp)) i
  have e' : ContDiffAt ℝ r (jointForce F) z := e
  rw [← q.iteratedFDeriv_comp_left e' le_rfl,(u.iteratedFDeriv ℝ r).eq_of_nhds]
  exact ((iteratedFDeriv ℝ r (tagged _ i) z).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (h.estimate i) (by positivity))

end ForceCost

end KSVacuum.Hessian.Coordinates
