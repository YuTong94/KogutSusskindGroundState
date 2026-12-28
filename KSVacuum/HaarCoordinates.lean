import KSVacuum.SmoothLog

/-!
# Real coordinates with the half-angle Lie algebra convention

The exponential is defined on all three-component vectors. We prove
both inverse identities in a fixed chart and bounds in the supremum norm.
-/
/- Adapted from YuTong94/LatticeDiscretizationLGT. See docs/Sources.md. -/
noncomputable section
namespace KSVacuum.Atlas
open NormedSpace

open scoped RealInnerProductSpace
def tangentCoord (i : Fin 3) (q : Q) := 2 * ⟪axisQ i,q⟫

local instance : NormedAlgebra ℚ Q := .restrictScalars ℚ ℝ _

def linkExp (t : ℝ) (a : Q) (ha : star a = -a) : SU2 :=
  ⟨exp (t • a),exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.mem_iff.mpr (by rw [Quaternion.star_smul,ha,smul_neg]))⟩

theorem linkExp_gap (t : ℝ) {a : Q} (ha : star a = -a) :
    gap (linkExp t a ha) ≤ |t| * ‖a‖ := by
  have hn (u : ℝ) : ‖exp (u • a) * a‖ ≤ ‖a‖ := by
    rw [norm_mul,show ‖exp (u • a)‖ = 1 from unit_norm (linkExp u a ha),one_mul]
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hasDerivAt_exp_smul_const a u).hasDerivWithinAt)
    (fun u _ => hn u) (Set.mem_univ 0) (Set.mem_univ t)
  rw [zero_smul,exp_zero,sub_zero,Real.norm_eq_abs,mul_comm] at h
  exact h

theorem log_chart :
    ∃ r : ℝ, 0 < r ∧ ∀ (t : ℝ) (a : Q) (ha : star a = -a), |t| * ‖a‖ < r →
      logQ (linkExp t a ha) = t • a := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp logQ_exp
  exact ⟨r,hr,fun t a ha ht => h (y := t • a) (by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs]; exact ht)⟩

abbrev Color := Fin 3 → ℝ

def embed : Color →L[ℝ] Q :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).smulRight (gen i)

theorem embed_apply (a : Color) : embed a = ∑ i, a i • gen i := by
  simp [embed,_root_.sum_apply]

theorem embed_skew (a : Color) : star (embed a) = -embed a := by
  rw [embed_apply]
  simp only [Fin.sum_univ_three,gen,axisQ]
  ext <;> simp

theorem embed_norm (a : Color) : ‖embed a‖ ≤ 3 * ‖a‖ := by
  rw [embed_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖a‖) ?_).trans_eq ?_)
  · intro i _
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (gen_norm _)).trans (norm_le_pi_norm a i)
  simp

theorem embed_coord (a : Color) (i : Fin 3) : tangentCoord i (embed a) = a i := by
  fin_cases i <;>
    simp [tangentCoord,embed_apply,Fin.sum_univ_three,gen,axisQ,Quaternion.inner_def] <;> ring

def angle (p : SU2) : Color := fun i => component i p

def rotate (a : Color) : SU2 := linkExp 1 (embed a) (embed_skew a)

theorem rotate_val (a : Color) : (rotate a : Q) = exp (embed a) := by
  change exp ((1:ℝ) • embed a) = _
  rw [one_smul]

@[simp] theorem rotate_zero : rotate 0 = 1 := by
  apply Subtype.ext
  rw [rotate_val,map_zero,exp_zero]
  rfl

@[simp] theorem angle_one : angle 1 = 0 := by
  funext i
  exact component_one i

theorem angle_embed (p : SU2) : embed (angle p) = logQ p := by
  have he := congrArg (fun z : Q => z.re) (logQ_skew p)
  simp only [Quaternion.re_star,Quaternion.re_neg] at he
  have hr : (logQ p).re = 0 := by linarith only [he]
  rw [embed_apply]
  ext <;> simp [Fin.sum_univ_three,angle,component,gen,axisQ,Quaternion.inner_def,
    hr] <;> ring

theorem rotate_angle {p : SU2} (hp : gap p < Chart.width/4) : rotate (angle p) = p := by
  apply Subtype.ext
  rw [rotate_val,angle_embed]
  exact exp_logQ hp

theorem angle_rotate :
    ∃ r : ℝ, 0 < r ∧ ∀ a : Color, ‖a‖ < r → angle (rotate a) = a := by
  obtain ⟨r,hr,h⟩ := log_chart
  refine ⟨r/3,by positivity,fun a ha => ?_⟩
  have he := h 1 (embed a) (embed_skew a) (by
    rw [abs_one,one_mul]
    exact (embed_norm _).trans_lt (by linarith))
  rw [one_smul] at he
  funext i
  change tangentCoord i (logQ (linkExp 1 (embed a) (embed_skew a))) = a i
  rw [he,embed_coord]

theorem rotate_gap (a : Color) : gap (rotate a) ≤ 3 * ‖a‖ := by
  refine (linkExp_gap 1 (embed_skew a)).trans ?_
  rw [abs_one,one_mul]
  exact embed_norm _

end KSVacuum.Atlas
