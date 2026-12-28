import KSVacuum.Matching
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Ring measures and the cost of exceptional slices

The base measure can be unnormalized. Strength comparison follows by
integrating the exponential tangent at the log ratio of the two traces.
Only one chosen time is used for the exceptional term.
-/

noncomputable section
open MeasureTheory Real
namespace KSVacuum.Tilt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def weight (a : ℝ) (p : Ω → ℝ) (ω : Ω) := exp (-a * p ω)

omit [MeasurableSpace Ω] in
theorem weight_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {a : ℝ} (ha : 0 ≤ a) (ω : Ω) :
    weight a p ω ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hp ω))

theorem tangent (a p L H : ℝ) :
    (1+L-H) * exp (-a*p) + a/2 * (exp (-a*p) * p) ≤
    exp (L-H) * exp (-(a/2)*p) := by
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp (L-H+a/2*p)) (exp_pos (-a*p)).le
  rw [← exp_add] at e
  rw [← exp_add, show L-H + -(a/2)*p = L-H+a/2*p + -a*p by ring]
  linarith

theorem half_bound {a L H : ℝ} {p : Ω → ℝ}
    (hw : Integrable (weight a p) μ) (hv : Integrable (weight (a/2) p) μ)
    (hp : Integrable (fun ω => weight a p ω * p ω) μ)
    (hL : (∫ ω, weight a p ω ∂μ) = exp L)
    (hH : (∫ ω, weight (a/2) p ω ∂μ) = exp H) :
    a/2 * (∫ ω, weight a p ω * p ω ∂μ) ≤ (H-L) * exp L := by
  have h := integral_mono ((hw.const_mul (1+L-H)).add (hp.const_mul (a/2)))
    (hv.const_mul (exp (L-H))) (fun ω => tangent a (p ω) L H)
  simp only [Pi.add_apply, integral_add (hw.const_mul _) (hp.const_mul _), integral_const_mul,
    hL, hH] at h
  rw [← exp_add, sub_add_cancel] at h
  linarith

/-- If every insertion has the same weighted first moment, then so does
the ring average, with no factor equal to the number of insertions. -/
theorem stationary {ι : Type*} [Fintype ι] [Nonempty ι] {w : Ω → ℝ}
    {p : ι → Ω → ℝ} {P : ℝ} (hp : ∀ i, Integrable (fun ω => w ω * p i ω) μ)
    (he : ∀ i, (∫ ω, w ω * p i ω ∂μ) = P) :
    (∫ ω, w ω * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, p i ω) ∂μ) = P := by
  have e (ω : Ω) : w ω * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, p i ω) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, w ω * p i ω := by
    rw [mul_left_comm, Finset.mul_sum]
  simp_rw [e]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hp i)]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

theorem expectation {t α L H P : ℝ} {p : Ω → ℝ}
    (hw : Integrable (weight (t*α) p) μ) (hv : Integrable (weight (t*α/2) p) μ)
    (hp : Integrable (fun ω => weight (t*α) p ω * p ω) μ)
    (hL : (∫ ω, weight (t*α) p ω ∂μ) = exp L)
    (hH : (∫ ω, weight (t*α/2) p ω ∂μ) = exp H)
    (he : (∫ ω, weight (t*α) p ω * p ω ∂μ) = exp L * P) :
    t * α * P / 2 ≤ H - L := by
  have e := half_bound hw hv hp hL hH
  rw [he] at e
  exact le_of_mul_le_mul_right (by linarith only [e] :
    t*α*P/2 * exp L ≤ (H-L)*exp L) (exp_pos L)

/-- A pointwise exceptional contribution F is charged under the base
measure. The ratio incurred in passing to the pin is explicit. -/
theorem weighted_gradient {w G P F : Ω → ℝ} {C : ℝ}
    (hw : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) (hf : ∀ ω, 0 ≤ F ω)
    (hg : ∀ ω, G ω ≤ C * P ω + F ω)
    (hi : Integrable (fun ω => w ω * G ω) μ)
    (hj : Integrable (fun ω => w ω * P ω) μ) (hk : Integrable F μ) :
    (∫ ω, w ω * G ω ∂μ) ≤ C * (∫ ω, w ω * P ω ∂μ) + (∫ ω, F ω ∂μ) := by
  rw [← integral_const_mul, ← integral_add (hj.const_mul C) hk]
  apply integral_mono hi ((hj.const_mul C).add hk)
  intro ω
  have e := mul_le_mul_of_nonneg_left (hg ω) (hw ω).1
  have f := mul_le_of_le_one_left (hf ω) (hw ω).2
  simp only [Pi.add_apply]
  linarith

theorem loss_factor {L₀ L B U E F : ℝ}
    (hbase : U - B ≤ L₀) (hdrop : L₀ - L ≤ 1)
    (hf : F ≤ exp U * E) (he : 0 ≤ E) :
    F ≤ exp L * (exp (1+B) * E) := by
  rw [← mul_assoc, ← exp_add]
  exact hf.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) he)

theorem physical_gradient {w g p f : Ω → ℝ} {C L₀ L B U E M P : ℝ}
    (hw : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) (hf : ∀ ω, 0 ≤ f ω)
    (hg : ∀ ω, g ω ≤ C * p ω + f ω)
    (hi : Integrable (fun ω => w ω * g ω) μ)
    (hj : Integrable (fun ω => w ω * p ω) μ) (hk : Integrable f μ)
    (hm : (∫ ω, w ω * g ω ∂μ) = exp L * M)
    (hp : (∫ ω, w ω * p ω ∂μ) = exp L * P)
    (hbase : U - B ≤ L₀)
    (he : 0 ≤ E) (hfail : (∫ ω, f ω ∂μ) ≤ exp U * E)
    (hdrop : L₀ - L ≤ 1) :
    M ≤ C * P + exp (1+B) * E := by
  have e := weighted_gradient hw hf hg hi hj hk
  rw [hm, hp] at e
  have h := loss_factor hbase hdrop hfail he
  apply le_of_mul_le_mul_left _ (exp_pos L)
  linarith

end KSVacuum.Tilt
