import KSVacuum.RowDominance

/-!
# Retaining rows by a measurable endpoint fraction

Only one fraction is needed for both sectors being compared. It may
encode the conditional probability of a good history at one endpoint.
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open scoped InnerProductSpace
namespace KSVacuum.Transfer

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

open Set Real

structure Retention (Ω : Type) [MeasurableSpace Ω] where
  w : Ω → ℝ
  meas : Measurable w
  bounds : ∀ x, w x ∈ Icc (0:ℝ) 1

namespace Retention
variable (u : Retention Ω)

def part (f : Ω → Space μ) (x : Ω) := u.w x • f x

theorem part_mem {f : Ω → Space μ} (h : MemLp f 2 μ) : MemLp (u.part f) 2 μ := by
  apply h.mono (u.meas.aestronglyMeasurable.smul h.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  change ‖u.w x • f x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (u.bounds x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (u.bounds x).2

theorem part_valid {f : Ω → Space μ} (h : ∀ᵐ x ∂μ, 0 ≤ f x) :
    (∀ᵐ x ∂μ, 0 ≤ u.part f x) ∧ (∀ᵐ x ∂μ, u.part f x ≤ f x) := by
  apply Filter.eventually_and.mp
  filter_upwards [h] with x hx
  refine ⟨(Lp.coeFn_nonneg _).mp ?_,(Lp.coeFn_le _ _).mp ?_⟩
  · filter_upwards [Lp.coeFn_smul (u.w x) (f x),(Lp.coeFn_nonneg _).mpr hx] with y k a
    rw [part,k,Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg (u.bounds x).1 a
  filter_upwards [Lp.coeFn_smul (u.w x) (f x),(Lp.coeFn_nonneg _).mpr hx] with y k a
  rw [part,k,Pi.smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_left a (u.bounds x).2

variable {r k : Rows μ} {a : ℝ}

def Acts (r : Rows μ) := r.good = u.part r.full

theorem marginal_le (hr : u.Acts r) (hk : u.Acts k) (h : r.Below k a)
    (ha : 0 ≤ a) (A : Set Ω) :
    a^2 * r.marginal A ≤ k.marginal A := by
  rw [Rows.marginal,Rows.marginal,← integral_const_mul]
  apply integral_mono_ae (r.goodL2.norm.integrable_sq.integrableOn.integrable.const_mul _)
    k.goodL2.norm.integrable_sq.integrableOn
  apply ae_restrict_of_ae
  filter_upwards [h.norm_le ha] with x hx
  unfold Acts at hr hk
  change a^2 * ‖r.good x‖^2 ≤ ‖k.good x‖^2
  rw [hr,hk,part,part,norm_smul,norm_smul,mul_pow,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)

theorem failure_eq (hr : u.Acts r) (x : Ω) :
    ⟪r.full x - r.good x,r.full x⟫_ℝ = (1-u.w x)*‖r.full x‖^2 := by
  unfold Acts at hr
  rw [hr,part,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  ring

theorem failure_le (hr : u.Acts r) (hk : u.Acts k) (h : r.Below k a) (ha : 0 ≤ a) :
    a^2 * r.failureMass ≤ k.failureMass := by
  rw [Rows.failureMass,Rows.failureMass,← integral_const_mul]
  apply integral_mono_ae (r.failure_integrable.const_mul _) k.failure_integrable
  filter_upwards [h.norm_le ha] with x hx
  change a^2 * ⟪_,_⟫_ℝ ≤ ⟪_,_⟫_ℝ
  rw [u.failure_eq hr,u.failure_eq hk,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr (u.bounds x).2)

end Retention
end KSVacuum.Transfer
