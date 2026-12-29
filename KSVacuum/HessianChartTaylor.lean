import KSVacuum.HessianChartSection

/-!
# Uniform control of one derivative from a quadratic bound on the function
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
open Metric Haar.Forest.Rect
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E × (I → ℝ) → ℝ} {u v : E} {R : ℝ}
variable {A D δ : ℝ}

theorem second_norm {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E → Y} {x : E} :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  have e := (iteratedFDeriv ℝ 2 f x).le_opNorm ![a,b]
  rw [iteratedFDeriv_two_apply,Fin.prod_univ_two,← mul_assoc] at e
  exact e

theorem quadratic_remainder {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} {x : E} (q : 0 ≤ B)
    (h : ∀ v ∈ closedBall (0 : E) R, ContDiffAt ℝ 2 f v)
    (b : ∀ v ∈ closedBall (0 : E) R, ‖iteratedFDeriv ℝ 2 f v‖ ≤ B)
    (hx : ‖x‖ ≤ R) :
    ‖f x - f 0 - fderiv ℝ f 0 x‖ ≤ B * R * R := by
  have hr := (norm_nonneg _).trans hx
  have m := mem_closedBall_self (x := (0 : E)) hr
  have a (v) (d : v ∈ closedBall (0 : E) R) : ‖fderiv ℝ f v - fderiv ℝ f 0‖ ≤ B * R := by
    have t := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := fderiv ℝ f)
      (fun y hy => ((h _ hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun y hy => second_norm.trans (b y hy)) m d
    rw [sub_zero] at t
    exact t.trans (mul_le_mul_of_nonneg_left (by rwa [mem_closedBall,dist_zero_right] at d) q)
  have k := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le'
    (fun v d => (h v d).differentiableAt (by norm_num)) a m
    (show x ∈ closedBall (0 : E) R by rwa [mem_closedBall,dist_zero_right])
  rw [sub_zero] at k
  exact k.trans (mul_le_mul_of_nonneg_left hx (mul_nonneg q hr))

theorem force_test (q : 0 ≤ B) (hr : 0 < R)
    (h : ∀ v ∈ closedBall (0 : I → ℝ) R, ContDiffAt ℝ 2 f v)
    (b : ∀ v ∈ closedBall (0 : I → ℝ) R, ‖iteratedFDeriv ℝ 2 f v‖ ≤ B)
    (a : ∀ v ∈ closedBall (0 : I → ℝ) R, |f v| ≤ A * R^2) (i : I) :
    |force f 0 i| ≤ (2*A+B) * R := by
  let y := R • axis i
  have l : ‖y‖ ≤ R := by
    rw [show y = R • axis i from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (axis_norm _)
  have e := quadratic_remainder q h b l
  have c := abs_sub (f y) (f 0)
  have z := a y (by rwa [mem_closedBall,dist_zero_right])
  have t := a _ (mem_closedBall_self hr.le)
  have m : fderiv ℝ f 0 y = R * force f 0 i := by rw [force,← smul_eq_mul,← map_smul]
  rw [m,Real.norm_eq_abs] at e
  rw [← mul_le_mul_iff_right₀ hr,← abs_of_pos hr,← abs_mul,abs_of_pos hr]
  exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp c,abs_le.mp e]))

theorem linear_small {x : ℝ} (h : 0 ≤ δ) (l : δ ≤ R) (p : 0 < R)
    (b : ∀ t, 0 < t → δ ≤ t → t ≤ R → x ≤ A*t) : x ≤ A*δ := by
  rcases h.eq_or_lt with rfl|q
  · have u : Tendsto (fun t : ℝ => A*t) (𝓝[>] 0) (𝓝 (A*0)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) tendsto_id).const_mul A
    exact ge_of_tendsto u (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with t ht htR
      exact b t ht (le_of_lt ht) (le_of_lt htR))
  exact b δ q le_rfl l

end KSVacuum.Hessian.Coordinates
