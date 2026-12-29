import KSVacuum.HessianChartTag

/-!
# Linearity of free-coordinate derivatives of joint actions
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

include u v in
theorem tagged_add :
    iteratedFDeriv ℝ r (tagged (U+W) i) z =
      iteratedFDeriv ℝ r (tagged U i) z + iteratedFDeriv ℝ r (tagged W i) z := by
  have e : tagged (U+W) i =ᶠ[𝓝 z] tagged U i + tagged W i := by
    filter_upwards [u.eventually (by simp),v.eventually (by simp)] with y hy gy
    rw [tagged,fderiv_add (hy.differentiableAt (by simp)) (gy.differentiableAt (by simp))]
    rfl
  rw [(e.iteratedFDeriv ℝ r).eq_of_nhds,iteratedFDeriv_add_apply
    (tagged_smooth i u) (tagged_smooth i v)]

include u in
theorem tagged_scale (c : ℝ) :
    iteratedFDeriv ℝ r (tagged (c • U) i) z = c • iteratedFDeriv ℝ r (tagged U i) z := by
  have e : tagged (c • U) i =ᶠ[𝓝 z] c • tagged U i := by
    filter_upwards [u.eventually (by simp)] with y hy
    rw [tagged,((hy.differentiableAt (by simp)).hasFDerivAt.const_smul c).fderiv]
    rfl
  rw [(e.iteratedFDeriv ℝ r).eq_of_nhds,iteratedFDeriv_const_smul_apply (tagged_smooth i u)]

theorem tagged_sum {A : Type} (S : Finset A) {H : A → E × (I → ℝ) → ℝ}
    (h : ∀ j ∈ S, ContDiffAt ℝ (↑(r+1 : ℕ)) (H j) z) :
    iteratedFDeriv ℝ r (tagged (∑ j ∈ S, H j) i) z =
      ∑ j ∈ S, iteratedFDeriv ℝ r (tagged (H j) i) z := by
  have e : tagged (∑ j ∈ S, H j) i =ᶠ[𝓝 z] ∑ j ∈ S, tagged (H j) i := by
    have a : ∀ᶠ y in 𝓝 z, ∀ j ∈ S, DifferentiableAt ℝ (H j) y :=
      (eventually_all_finite S.finite_toSet).mpr fun j hj =>
        ((h j hj).eventually (by simp)).mono fun _ w => w.differentiableAt (by simp)
    filter_upwards [a] with y hy
    rw [tagged,fderiv_sum hy,_root_.sum_apply,Finset.sum_apply]
    rfl
  rw [(e.iteratedFDeriv ℝ r).eq_of_nhds,iteratedFDeriv_sum_apply
    (fun j hj => tagged_smooth i (h j hj))]

end KSVacuum.Hessian.Coordinates
