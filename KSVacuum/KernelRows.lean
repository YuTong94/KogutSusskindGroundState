import KSVacuum.CompactTransfer
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder

/-!
# From two-plane estimates to the operator comparison on real L²

One row family for each observation plane has the required marginal
square norm. The two families share the same full heat operator.
-/

noncomputable section
open MeasureTheory Filter Real
namespace KSVacuum.Transfer

abbrev Space {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) := Lp ℝ 2 μ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem inner_nonnegative {f g : Space μ} (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ inner ℝ f g := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [(Lp.coeFn_nonneg f).mpr hf, (Lp.coeFn_nonneg g).mpr hg] with x hx hy
  rw [Real.inner_apply]
  exact mul_nonneg hx hy

theorem inner_mono {f g h : Space μ} (hf : 0 ≤ f) (hgh : g ≤ h) :
    inner ℝ f g ≤ inner ℝ f h := by
  have e := inner_nonnegative hf (sub_nonneg.mpr hgh)
  rwa [inner_sub_right, sub_nonneg] at e

/-- A kernel operator and the kernel obtained by keeping good histories.
The section functions are actual L² classes, with Bochner square
integrability in the other variable. -/
structure Rows (μ : Measure Ω) where
  K : Space μ →L[ℝ] Space μ
  full : Ω → Space μ
  good : Ω → Space μ
  fullL2 : MemLp full 2 μ
  goodL2 : MemLp good 2 μ
  action : ∀ f, ⇑(K f) =ᵐ[μ] fun x => inner ℝ (full x) f
  nonneg : ∀ᵐ x ∂μ, 0 ≤ good x
  restrict : ∀ᵐ x ∂μ, good x ≤ full x

namespace Rows
variable (r : Rows μ)

def H : Space μ := r.goodL2.norm.toLp _

def error : Space μ := (r.fullL2.sub r.goodL2).norm.toLp _

def failureMass : ℝ := ∫ x, inner ℝ (r.full x - r.good x) (r.full x) ∂μ

def Minorization (c : ℝ) (s : Rows μ := r) : Prop :=
  ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, c * ‖r.good x‖ * ‖s.good y‖ ≤ r.full x y

theorem H_eq : ⇑r.H =ᵐ[μ] fun x => ‖r.good x‖ := r.goodL2.norm.coeFn_toLp

theorem error_eq : ⇑r.error =ᵐ[μ] fun x => ‖r.full x - r.good x‖ :=
  (r.fullL2.sub r.goodL2).norm.coeFn_toLp

theorem H_nonneg : 0 ≤ r.H := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [r.H_eq] with x hx
  rw [hx]
  exact norm_nonneg _

theorem failure_integrable :
    Integrable (fun x => inner ℝ (r.full x - r.good x) (r.full x)) μ := by
  have he := r.fullL2.sub r.goodL2
  apply (he.norm.integrable_mul r.fullL2.norm).mono'
  · exact he.aestronglyMeasurable.inner r.fullL2.aestronglyMeasurable
  · exact Eventually.of_forall (fun _ => norm_inner_le_norm _ _)

theorem hs_bound : ‖r.error‖^2 ≤ r.failureMass := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, failureMass]
  apply integral_mono_ae (L2.integrable_inner _ _) r.failure_integrable
  filter_upwards [r.error_eq, r.nonneg, r.restrict] with x hx hb hk
  rw [Real.inner_apply, hx, ← sq, ← real_inner_self_eq_norm_sq]
  exact inner_mono (sub_nonneg.mpr hk) (sub_le_self _ hb)

theorem minor {s : Rows μ} {c : ℝ} (hm : r.Minorization c s) {f g : Space μ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    c * inner ℝ f r.H * inner ℝ g s.H ≤ inner ℝ f (r.K g) := by
  have hk : (c * inner ℝ g s.H) • r.H ≤ r.K g := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [r.action g, hm, r.H_eq, Lp.coeFn_smul (c * inner ℝ g s.H) r.H]
      with x hx hl he hs
    have hrow : (c * ‖r.good x‖) • s.H ≤ r.full x := by
      apply (Lp.coeFn_le _ _).mp
      filter_upwards [hl, s.H_eq, Lp.coeFn_smul (c * ‖r.good x‖) s.H] with y hy he' hs'
      rw [hs', Pi.smul_apply, he', smul_eq_mul]
      exact hy
    rw [hx, hs, Pi.smul_apply, he, smul_eq_mul, real_inner_comm g]
    have hi := inner_mono hg hrow
    rw [real_inner_smul_right] at hi
    linarith only [hi]
  have e := inner_mono hf hk
  rw [real_inner_smul_right] at e
  linarith only [e]

theorem major {f : Space μ} (hf : 0 ≤ f) :
    inner ℝ f (r.K f) ≤ ‖f‖ * (inner ℝ f r.H + ‖f‖ * ‖r.error‖) := by
  have hk : r.K f ≤ ‖f‖ • (r.H + r.error) := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [r.action f, r.H_eq, r.error_eq, Lp.coeFn_smul ‖f‖ (r.H + r.error),
      Lp.coeFn_add r.H r.error] with x hx hh he hs ha
    rw [hx, hs, Pi.smul_apply, ha, Pi.add_apply, hh, he, smul_eq_mul, real_inner_comm f]
    apply (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans _)
    exact mul_le_mul_of_nonneg_left (by
      rw [add_comm]
      simpa only [sub_add_cancel] using norm_add_le (r.full x - r.good x) (r.good x))
      (norm_nonneg _)
  have e := inner_mono hf hk
  rw [real_inner_smul_right, inner_add_right] at e
  exact e.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _))) (norm_nonneg _))

theorem plane_bound (he : r.failureMass ≤ 1/1000000) : PlaneBound r.K r.H := by
  have h : ‖r.error‖ ≤ 1/1000 := by nlinarith [r.hs_bound, norm_nonneg r.error]
  refine ⟨fun _ hf => inner_nonnegative hf r.H_nonneg,?_⟩
  intro f hf
  apply (r.major hf).trans
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))) (norm_nonneg _)

theorem comparison {s : Rows μ} {c : ℝ} (hc : 0 < c) (hn : ‖r.K‖ ≤ 1)
    (hm : r.Minorization c s) (he : r.failureMass ≤ 1/1000000)
    (hs : s.failureMass ≤ 1/1000000) (hk : r.K = s.K) :
    Comparison r.K r.H s.H c :=
  ⟨hc,hn,r.plane_bound he,hk.symm ▸ s.plane_bound hs,fun _ _ hf hg => r.minor hm hf hg⟩

end Rows
end KSVacuum.Transfer
