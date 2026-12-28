import KSVacuum.PhysicalMultiplier

/-!
# A heat estimate for vectors with a small kinetic eigenvalue residual
-/

noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

set_option maxRecDepth 8000

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

namespace Problem
open Finset

theorem decay_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    |exp (-t*a) - exp (-t*b)| ≤ t*|a-b| := by
  have s (u v : ℝ) (hu : 0 ≤ u) : exp (-t*u) - exp (-t*v) ≤ t*|u-v| := by
    have k := mul_le_mul_of_nonneg_left (add_one_le_exp (-t*v - -t*u))
      (exp_pos (-t*u)).le
    rw [← exp_add,add_sub_cancel] at k
    have l := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hu)
    linarith only [k, mul_le_mul_of_nonneg_left (neg_le_abs (u-v))
      (mul_nonneg (exp_pos (-t*u)).le ht.le),
      mul_le_mul_of_nonneg_right l (mul_nonneg ht.le (abs_nonneg (u-v)))]
  exact abs_sub_le_iff.mpr ⟨s _ _ ha,abs_sub_comm a b ▸ s b a hb⟩

def KineticResidual (w : p.State) (r : ℝ) (V : Hilbert N) : Prop :=
  ∀ k : ℕ, ((p.level k/p.x - r:ℝ):ℂ) * ⟪(p.vector k).val,w.val⟫_ℂ =
    (((p.x^2)⁻¹:ℝ):ℂ) * ⟪(p.vector k).val,V⟫_ℂ

theorem real_modes_complex :
    Orthonormal ℂ (fun k => (p.vector k).val) :=
  orthonormal_iff_ite.mpr fun i j => orthonormal_iff_ite.mp p.orth i j

theorem physical_coefficient (ht : 0 < t) (k : ℕ) (f : RealSpace N) :
    ⟪(p.vector k).val,includeReal N ((p.physicalHeat ht).op f)⟫_ℂ =
      (exp (-t*(p.level k/p.x)):ℂ) * ⟪(p.vector k).val,includeReal N f⟫_ℂ := by
  rw [p.basis_coefficient,p.basis_coefficient,← Complex.ofReal_mul]
  have h := (p.physicalHeat ht).coefficient k f
  change ⟪p.basisReal k,(p.physicalHeat ht).op f⟫_ℝ =
    exp (-(t/p.x)*(p.level k-0))*⟪p.basisReal k,f⟫_ℝ at h
  rw [h,sub_zero,neg_div',div_mul_eq_mul_div,mul_div_assoc]

variable {w : p.State} {r : ℝ} {V : Hilbert N}

theorem residual_bound (ht : 0 < t) (hr : 0 ≤ r) (h : p.KineticResidual w r V)
    (k : ℕ) (f : RealSpace N) :
    ‖⟪(⟪p.vector k,w⟫_ℂ • p.vector k : p.State).val,
        includeReal N ((p.physicalHeat ht).op f)⟫_ℂ -
      (exp (-t*r):ℂ) * ⟪(⟪p.vector k,w⟫_ℂ • p.vector k : p.State).val,includeReal N f⟫_ℂ‖ ≤
    t*(p.x^2)⁻¹ * (‖⟪(p.vector k).val,V⟫_ℂ‖^2 + ‖⟪(p.vector k).val,includeReal N f⟫_ℂ‖^2) := by
  have e := congrArg norm (h k)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity : 0 ≤ (p.x^2)⁻¹)] at e
  rw [Submodule.coe_smul_of_tower,inner_smul_left,inner_smul_left,p.physical_coefficient]
  set a := ⟪(p.vector k).val,includeReal N f⟫_ℂ
  set b := ⟪(p.vector k).val,V⟫_ℂ
  change ‖conj ⟪(p.vector k).val,w.val⟫_ℂ * (_*a) -
    (exp (-t*r):ℂ) * (conj ⟪(p.vector k).val,w.val⟫_ℂ * a)‖ ≤ _
  rw [mul_left_comm,← mul_assoc,← mul_assoc,← sub_mul,← sub_mul,← Complex.ofReal_sub,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (decay_sub (div_nonneg (p.nonneg k) p.hx.le) hr ht) (norm_nonneg _)) (norm_nonneg _)).trans ?_
  rw [mul_assoc t _ ‖_‖,e]
  have l : ‖b‖ * ‖a‖ ≤ ‖b‖^2 + ‖a‖^2 := by
    nlinarith [sq_nonneg (‖b‖-‖a‖),sq_nonneg ‖b‖,sq_nonneg ‖a‖]
  convert mul_le_mul_of_nonneg_left l (show 0 ≤ t*(p.x^2)⁻¹ by positivity) using 1
  ring

theorem physical_residual (ht : 0 < t) (hr : 0 ≤ r) (h : p.KineticResidual w r V)
    (f : RealSpace N) :
    ‖⟪w.val,includeReal N ((p.physicalHeat ht).op f)⟫_ℂ -
      (exp (-t*r):ℂ) * ⟪w.val,includeReal N f⟫_ℂ‖ ≤
    t*(p.x^2)⁻¹ * (‖V‖^2 + ‖f‖^2) := by
  refine le_of_tendsto
    (((p.converges w).inner (tendsto_const_nhds
      (x := includeReal N ((p.physicalHeat ht).op f)))).sub
    (((p.converges w).inner (tendsto_const_nhds
      (x := includeReal N f))).const_mul (exp (-t*r):ℂ))).norm ?_
  filter_upwards with n
  rw [prefixSum,Submodule.coe_sum,sum_inner,sum_inner,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => p.residual_bound ht hr h k f).trans ?_)
  rw [← mul_sum,sum_add_distrib,← real_norm f]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (p.real_modes_complex.sum_inner_products_le V)
    (p.real_modes_complex.sum_inner_products_le (includeReal N f))) (by positivity)

end Problem

end KSVacuum.Physical
