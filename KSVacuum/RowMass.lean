import KSVacuum.KernelRows
import KSVacuum.Rectangles

/-!
# Squared kernel masses on rectangles

We realize restriction to a measurable set as a contraction on L².
In particular all iterated integrals in the two-plane argument exist,
even without a jointly chosen representative of a function-valued row.
-/

noncomputable section
open MeasureTheory Filter
namespace KSVacuum.Transfer
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : Set Ω}

def mask (h : MeasurableSet B) (f : Space μ) : Space μ :=
  (MemLp.indicator h.nullMeasurableSet (Lp.memLp f)).toLp _

theorem mask_eq (h : MeasurableSet B) (f : Space μ) :
    ⇑(mask h f) =ᵐ[μ] B.indicator (⇑f) :=
  (MemLp.indicator h.nullMeasurableSet (Lp.memLp f)).coeFn_toLp

def maskCLM (μ : Measure Ω) (h : MeasurableSet B) : Space μ →L[ℝ] Space μ :=
  LinearMap.mkContinuous
    ({ toFun := mask h
       map_add' := by
         intro f g
         apply Lp.ext
         filter_upwards [mask_eq h (f+g), mask_eq h f, mask_eq h g, Lp.coeFn_add f g,
           Lp.coeFn_add (mask h f) (mask h g)] with x e hf hg k l
         simp only [l, Pi.add_apply, hf, hg, e]
         by_cases hx : x ∈ B
         · rw [Set.indicator_of_mem hx, k, Pi.add_apply, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
         · simp [hx]
       map_smul' := by
         intro c f
         apply Lp.ext
         filter_upwards [mask_eq h (c • f), mask_eq h f, Lp.coeFn_smul c f,
           Lp.coeFn_smul c (mask h f)] with x e hf k l
         simp only [RingHom.id_apply, l, Pi.smul_apply, hf, e]
         by_cases hx : x ∈ B <;> simp [hx, k] } : Space μ →ₗ[ℝ] Space μ)
    1 (by
      intro f
      rw [one_mul]
      change ‖mask h f‖ ≤ ‖f‖
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [mask_eq h f] with x hx
      rw [hx]
      by_cases k : x ∈ B <;> simp [k])

theorem mask_squared (h : MeasurableSet B) (f : Space μ) :
    (∫ y in B, f y ^ 2 ∂μ) = ‖maskCLM μ h f‖^2 := by
  change _ = ‖mask h f‖^2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator h]
  apply integral_congr_ae
  filter_upwards [mask_eq h f] with x hx
  rw [Real.inner_apply, hx]
  by_cases k : x ∈ B <;> simp [k,sq]

theorem row_square_integrable {k : Ω → Space μ} (hk : MemLp k 2 μ) (h : MeasurableSet B) :
    Integrable (fun x => ∫ y in B, k x y ^ 2 ∂μ) μ := by
  simp_rw [mask_squared h]
  exact (hk.continuousLinearMap_comp (maskCLM μ h)).norm.integrable_sq

namespace Rows
variable (r : Rows μ)

def marginal (A : Set Ω) := ∫ x in A, ‖r.good x‖^2 ∂μ

def joint (A B : Set Ω) := ∫ x in A, ∫ y in B, r.full x y ^ 2 ∂μ ∂μ

/-- Two-plane joining estimate in unnormalized units. Q is the shifted
trace at the period 2t, so each probability carries one factor 1/Q. -/
def Joins (Q a : ℝ) (s : Rows μ := r) : Prop :=
  ∀ A B, MeasurableSet A → MeasurableSet B →
    a * (r.marginal A / Q) * (s.marginal B / Q) ≤ r.joint A B / Q

theorem joint_lower {s : Rows μ} [MeasureTheory.IsSeparable μ] {Q a : ℝ} (hq : 0 < Q)
    (hj : r.Joins Q a s) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      a/Q * ‖r.good x‖^2 * ‖s.good y‖^2 ≤ r.full x y ^ 2 := by
  have h := r.goodL2.norm.integrable_sq
  refine rectangle_ae (f := fun x y => a/Q * ‖r.good x‖^2 * ‖s.good y‖^2)
    (g := fun x y => r.full x y ^ 2) (fun x => s.goodL2.norm.integrable_sq.const_mul _) (fun x => (Lp.memLp _).integrable_sq)
    ?_ (fun _ hb => row_square_integrable r.fullL2 hb) ?_
  · intro B _
    simp_rw [integral_const_mul]
    exact (h.const_mul (a/Q)).mul_const _
  · intro A B ha hb
    simp_rw [integral_const_mul, integral_mul_const, integral_const_mul]
    have e := hj A B ha hb
    change a/Q * r.marginal A * s.marginal B ≤ r.joint A B
    field_simp at e ⊢
    linarith

theorem minorization {s : Rows μ} [MeasureTheory.IsSeparable μ] {Q a C : ℝ} (hq : 0 < Q) (ha : 0 < a)
    (hc : Q ≤ C) (hj : r.Joins Q a s) : r.Minorization (Real.sqrt (a/C)) s := by
  have hc' := hq.trans_le hc
  filter_upwards [r.joint_lower hq hj, r.nonneg, r.restrict] with x hx hh hk
  filter_upwards [hx, (Lp.coeFn_nonneg _).mpr (hh.trans hk)] with y hy hy'
  apply le_of_sq_le_sq _ (show 0 ≤ r.full x y from hy')
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ a/C)]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ha.le hq hc) (sq_nonneg _))
    (sq_nonneg _)) hy

end Rows
end KSVacuum.Transfer
