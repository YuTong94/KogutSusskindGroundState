import KSVacuum.QuaternionHaar
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quaternion logarithm in an invariant chart

Use the full four-real-dimensional exponential near zero. Its inverse
is analytic at identity. Uniqueness on a small ball gives conjugation
equivariance and the imaginary condition on the unit quaternions.
-/

/- Adapted from YuTong94/LatticeDiscretizationLGT. See docs/Sources.md. -/
noncomputable section
namespace KSVacuum.Atlas
open Filter Topology NormedSpace
open scoped ContDiff


abbrev SU2 := Haar.GroupQ
abbrev Q := Quaternion ℝ
abbrev linkHaar := Haar.probability

theorem unit_norm (p : SU2) : ‖(p:Q)‖ = 1 := Haar.repr_unit p

def axisQ (j : Fin 3) : Quaternion ℝ :=
  ![⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩] j

private theorem one_components : (1 : Quaternion ℝ) = ⟨1,0,0,0⟩ := rfl

theorem axisQ_sq (j : Fin 3) : axisQ j * axisQ j = -1 := by
  fin_cases j <;> ext <;> norm_num [axisQ, one_components, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]

def gen (j : Fin 3) := (1/2:ℝ) • axisQ j

theorem gen_norm (j : Fin 3) : ‖gen j‖ ≤ 1 := by
  have h := congrArg norm (axisQ_sq j)
  rw [norm_mul,norm_neg,norm_one] at h
  rw [gen,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  nlinarith only [h]

def inverse : Q →L[ℝ] Q :=
  { toFun := star
    map_add' := star_add
    map_smul' := by intro r x; simp
    cont := continuous_star }

def gap (q : SU2) := ‖(q:Q)-1‖

@[simp] theorem gap_one : gap 1 = 0 := by change ‖(1:Q)-1‖ = 0; simp

def adj (h : SU2) (q : Q) := (h:Q) * q * ((h:Q))⁻¹

theorem unit_ne (h : SU2) : (h:Q) ≠ 0 := norm_pos_iff.mp (by rw [unit_norm]; exact one_pos)

theorem adj_norm (h : SU2) (q : Q) : ‖adj h q‖ = ‖q‖ := by
  rw [adj,norm_mul,norm_mul,norm_inv,unit_norm,inv_one,one_mul,mul_one]

theorem adj_dist (h : SU2) (q : Q) : ‖adj h q - 1‖ = ‖q - 1‖ := by
  have he : adj h (q - 1) = adj h q - 1 := by
    rw [adj,adj,mul_sub,sub_mul,mul_one,mul_inv_cancel₀ (unit_ne h)]
  rw [← he,adj_norm]

namespace Chart

def idEquiv := ContinuousLinearEquiv.refl ℝ Q

theorem diff : HasStrictFDerivAt (exp) (idEquiv : Q →L[ℝ] Q) 0 :=
  hasStrictFDerivAt_exp_zero

def raw := diff.localInverse (exp) idEquiv 0

theorem raw_deriv : HasStrictFDerivAt raw (1 : Q →L[ℝ] Q) 1 := by
  have h := diff.to_localInverse
  rw [exp_zero] at h
  exact h

theorem raw_smooth : ContDiffAt ℝ ω raw 1 := by
  have ha : ContDiffAt ℝ ω (exp) (0 : Q) := (exp_analytic _).contDiffAt
  have h := ha.to_localInverse diff.hasFDerivAt (by simp)
  rw [exp_zero] at h
  exact h

theorem left : ∀ᶠ x : Q in 𝓝 0, raw (exp x) = x := diff.eventually_left_inverse

theorem right : ∀ᶠ q : Q in 𝓝 1, exp (raw q) = q := by
  have h := diff.eventually_right_inverse
  rw [exp_zero] at h
  exact h

@[simp] theorem raw_one : raw 1 = 0 := by
  simpa only [exp_zero] using left.self_of_nhds

def radius := (Metric.eventually_nhds_iff.mp left).choose

theorem radius_pos : 0 < radius := (Metric.eventually_nhds_iff.mp left).choose_spec.1

theorem inverse {x : Q} (h : ‖x‖ < radius) : raw (exp x) = x :=
  (Metric.eventually_nhds_iff.mp left).choose_spec.2 (by rwa [dist_zero_right])

def Valid (q : Q) : Prop :=
  ContDiffAt ℝ ω raw q ∧ exp (raw q) = q ∧ ‖raw q‖ < radius

theorem valid_near : ∀ᶠ q in 𝓝 (1 : Q), Valid q := by
  have h : ‖raw (1:Q)‖ < radius := by simpa using radius_pos
  exact (raw_smooth.eventually (by simp)).and
    (right.and (raw_deriv.continuousAt.norm.eventually (gt_mem_nhds h)))

def width := (Metric.eventually_nhds_iff.mp valid_near).choose
theorem width_pos : 0 < width := (Metric.eventually_nhds_iff.mp valid_near).choose_spec.1
theorem valid {q : Q} (h : ‖q-1‖ < width) : Valid q :=
  (Metric.eventually_nhds_iff.mp valid_near).choose_spec.2 (by rwa [dist_eq_norm])

local instance : NormedAlgebra ℚ Q := .restrictScalars ℚ ℝ _

theorem equivariant (g : SU2) {q : Q} (h : ‖q-1‖ < width) :
    raw (adj g q) = adj g (raw q) := by
  have hp := valid h
  have he : exp (adj g (raw q)) = adj g q := by
    rw [adj,adj,exp_conj _ _ (unit_ne g),hp.2.1]
  rw [← he]
  exact inverse (by rw [adj_norm]; exact hp.2.2)

theorem skew (q : SU2) (h : ‖(q:Q) - 1‖ < width) : star (raw q) = -raw q := by
  have hp := valid h
  have he : exp (star (raw q)) = exp (-raw q) := by
    rw [← star_exp,exp_neg,hp.2.1]
    exact (Unitary.coe_inv q)
  have h₁ := inverse (show ‖star (raw q)‖ < radius by rw [norm_star]; exact hp.2.2)
  have h₂ := inverse (show ‖-raw q‖ < radius by rw [norm_neg]; exact hp.2.2)
  rw [← h₁,he,h₂]

end Chart
end KSVacuum.Atlas
