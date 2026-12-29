import KSVacuum.HessianChartImplicitBound

/-!
# Repeated joint derivatives with one prescribed free-coordinate derivative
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

def tagged (U : E × (I → ℝ) → ℝ) (i : I) (z : E × (I → ℝ)) :=
  fderiv ℝ U z (0,axis i)

include u

theorem tagged_smooth : ContDiffAt ℝ r (tagged U i) z :=
  (u.fderiv_right (m := r) (by simp)).clm_apply contDiffAt_const

theorem tagged_bound :
    ‖iteratedFDeriv ℝ r (tagged U i) z‖ ≤ ‖iteratedFDeriv ℝ (r+1) U z‖ := by
  have e : ‖((0:E),axis i)‖ ≤ 1 := by
    rw [Prod.norm_def,norm_zero]
    exact max_le zero_le_one (axis_norm i)
  exact (norm_iteratedFDeriv_clm_apply_const (c := ((0:E),axis i))
    (u.fderiv_right (m := r) (by simp)) (n := r) le_rfl).trans
      (by rw [norm_iteratedFDeriv_fderiv]; exact mul_le_of_le_one_left (norm_nonneg _) e)

theorem tagged_zero (p : ∀ (a : E) (x y : I → ℝ), (∀ j, j ≠ i → x j = y j) → U (a,x) = U (a,y)) :
    iteratedFDeriv ℝ r (tagged U i) z = 0 := by
  have e : tagged U i =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
    filter_upwards [u.eventually (by simp)] with y hy
    have d := hy.differentiableAt (by simp)
    change fderiv ℝ U y (0,axis i) = 0
    refine (joint_force_formula (F := Function.curry U) (a := y.1) (x := y.2) d i).symm.trans ?_
    rw [jointForce,← Coordinates.one]
    have a : ContDiffAt ℝ 1 (Function.curry U y.1) y.2 :=
      (hy.of_le (m := 1) (by simp)).comp y.2 (f := fun t => (y.1,t))
        (contDiffAt_const.prodMk contDiffAt_id)
    exact entry_zero ![i] a 0 (p y.1)
  rw [(e.iteratedFDeriv ℝ r).eq_of_nhds]
  cases r with
  | zero => ext; simp
  | succ r => simp

end KSVacuum.Hessian.Coordinates
